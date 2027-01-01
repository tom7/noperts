module

public import MinimalityExtra.TricappedInequalities.OrdersAtOneView
public import MinimalityExtra.TricappedChordRow
public import MinimalityExtra.TricappedSignsAlongAHubEdge
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
# Two more inequalities for a tetrahedron with three caps

Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3`, and `eᵢ = 1 - 1 / dᵢ`. If the solid is not locally Rupert, then

* `first_row`: `l · ((1 - r) l - e₁ m + r e₁ w) ≥ 0`,
* `second_row`: `w · (-e₃ l + p e₃ m + (1 - p) w) ≥ 0`.

Both are conditions on outlines. In the view next to the direction of the second factor the outline is one of four (first row) or eight (second row)
hexagons and smaller polygons, and all their turns have the right sign at the corner `1` or `3`. So the inequality follows from `outline_row`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TricappedTwoOutlineRows

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  TricappedOrdersAtOneView MinimalityExtra.TricappedSignsAlongAHubEdge

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! ### Lexicographic signs -/

/-- `a + ε b + ε² c` is positive for the small positive `ε`. -/
def LexPos (a b c : ℝ) : Prop := 0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ 0 < c)

theorem lex_first {a b c : ℝ} (h : 0 < a) : LexPos a b c := Or.inl h

theorem lex_second {a b c : ℝ} (h : 0 ≤ a) (k : 0 < b) : LexPos a b c := by
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl k⟩

theorem lex_third {a b c : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) (j : 0 < c) : LexPos a b c := by
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  refine Or.inr ⟨h.symm, ?_⟩
  rcases k.lt_or_eq with k | k
  · exact Or.inl k
  · exact Or.inr ⟨k.symm, j⟩

theorem eventually_lex {a b c : ℝ} (h : LexPos a b c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * b + ε ^ 2 * c := by
  have near : ∀ f : ℝ → ℝ, Continuous f → 0 < f 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
    fun f cf h0 => nhdsWithin_le_nhds (cf.continuousAt.eventually_const_lt h0)
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact near _ (by fun_prop) (by simpa using h)
  · filter_upwards [pos, near (fun ε => b + ε * c) (by fun_prop) (by simpa using h)] with ε e0 e1
    linear_combination mul_pos e0 e1
  · filter_upwards [pos] with ε e0
    linear_combination mul_pos (pow_pos e0 2) h

/-! ### Outlines in coordinates -/

/-- `δ_a δ_b δ_j` times the determinant of `P_b - P_a`, `P_j - P_a` and `ξ`, where `P_i = N_i / δ_i`. -/
def orient (N : Fin 7 → ℝ × ℝ × ℝ) (δ : Fin 7 → ℝ) (a b j : Fin 7) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  δ a * det3c (N b) (N j) ξ - δ b * det3c (N a) (N j) ξ + δ j * det3c (N a) (N b) ξ

theorem det3c_points {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} (d : ∀ i, 0 < δ i) (a b c e : Fin 7) (ξ : ℝ × ℝ × ℝ) :
    det3c ((δ b)⁻¹ • N b - (δ a)⁻¹ • N a) ((δ c)⁻¹ • N c - (δ e)⁻¹ • N e) ξ =
      (δ a * δ e * det3c (N b) (N c) ξ - δ b * δ e * det3c (N a) (N c) ξ - δ a * δ c * det3c (N b) (N e) ξ +
        δ b * δ c * det3c (N a) (N e) ξ) / (δ a * δ b * δ c * δ e) := by
  have := (d a).ne'
  have := (d b).ne'
  have := (d c).ne'
  have := (d e).ne'
  simp only [det3c, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  field_simp
  ring

theorem first_turn {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} (d : ∀ i, 0 < δ i) (a b c : Fin 7) (ξ : ℝ × ℝ × ℝ) :
    det3c ((δ b)⁻¹ • N b - (δ a)⁻¹ • N a) ((δ c)⁻¹ • N c - (δ a)⁻¹ • N a) ξ = orient N δ a b c ξ / (δ a * δ b * δ c) := by
  have e : det3c (N a) (N a) ξ = 0 := by simp only [det3c]; ring
  have f : det3c (N b) (N a) ξ = -det3c (N a) (N b) ξ := by simp only [det3c]; ring
  rw [det3c_points d, e, f, orient, div_eq_div_iff]
  · ring
  all_goals
    have := d a
    have := d b
    have := d c
    positivity

theorem second_turn {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} (d : ∀ i, 0 < δ i) (a b c : Fin 7) (ξ : ℝ × ℝ × ℝ) :
    det3c ((δ b)⁻¹ • N b - (δ a)⁻¹ • N a) ((δ c)⁻¹ • N c - (δ b)⁻¹ • N b) ξ = orient N δ a b c ξ / (δ a * δ b * δ c) := by
  rw [← first_turn d]
  simp only [det3c, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

/-- The edges at the hub are independent. -/
theorem det_edges (M : Model x L) : det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  have key : ∀ a b c e f g : ℝ³, det3 a b c * det3 e f g =
      ⟪a, e⟫ * (⟪b, f⟫ * ⟪c, g⟫ - ⟪b, g⟫ * ⟪c, f⟫) - ⟪a, f⟫ * (⟪b, e⟫ * ⟪c, g⟫ - ⟪b, g⟫ * ⟪c, e⟫) +
        ⟪a, g⟫ * (⟪b, e⟫ * ⟪c, f⟫ - ⟪b, f⟫ * ⟪c, e⟫) := by
    intro a b c e f g
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  intro h
  have k := key (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) e f g
  have c1 := coords_vec F (1, 0, 0)
  have c2 := coords_vec F (0, 1, 0)
  have c3 := coords_vec F (0, 0, 1)
  simp only [vec, one_smul, zero_smul, add_zero, zero_add] at c1 c2 c3
  rw [h, zero_mul, real_inner_comm e, real_inner_comm e (x 2 - x 0), real_inner_comm e (x 3 - x 0), real_inner_comm f (x 1 - x 0),
    real_inner_comm f (x 2 - x 0), real_inner_comm f (x 3 - x 0), real_inner_comm g (x 1 - x 0), real_inner_comm g (x 2 - x 0),
    real_inner_comm g (x 3 - x 0), c1.1, c1.2.1, c1.2.2, c2.1, c2.2.1, c2.2.2, c3.1, c3.2.1, c3.2.2] at k
  norm_num at k

/-- **The row of an outline in coordinates.** The corners are `x₀ + (a l + b m + c w)` with `(a, b, c) = N_i / δ_i`. If the polygon `r` is the
outline in the views `z + ε t + ε² v` for the small `ε > 0`, and no turn is negative at `t`, then `z · t ≥ 0`. -/
theorem row_of_orient (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (N : Fin 7 → ℝ × ℝ × ℝ) (δ : Fin 7 → ℝ) (d : ∀ i, 0 < δ i)
    (hP : ∀ i, δ i • (x i - x 0) = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (N i)) {n : ℕ} (r : Fin (n + 3) → Fin 7)
    (inj : Function.Injective r) (z t v : ℝ × ℝ × ℝ)
    (edge : ∀ i j, j ≠ r i → j ≠ r (i + 1) →
      LexPos (orient N δ (r i) (r (i + 1)) j z) (orient N δ (r i) (r (i + 1)) j t) (orient N δ (r i) (r (i + 1)) j v))
    (turn : ∀ i, 0 ≤ orient N δ (r i) (r (i + 1)) (r (i + 2)) t) : 0 ≤ L.dot z t := by
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set σ := det3 l m w with hσ
  have σ0 : σ ≠ 0 := det_edges M
  have σ2 : 0 < σ * σ := mul_self_pos.2 σ0
  have diff : ∀ a b, x b - x a = vec l m w ((δ b)⁻¹ • N b - (δ a)⁻¹ • N a) := by
    intro a b
    have h : ∀ i, x i - x 0 = vec l m w ((δ i)⁻¹ • N i) := by
      intro i
      have k := congrArg (fun y => (δ i)⁻¹ • y) (hP i)
      simp only [inv_smul_smul₀ (d i).ne'] at k
      rw [k]
      simp only [vec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      module
    rw [show x b - x a = (x b - x 0) - (x a - x 0) by abel, h, h]
    simp only [vec, Prod.fst_sub, Prod.snd_sub]
    module
  have prod : ∀ a b c : Fin 7, 0 < δ a * δ b * δ c := fun a b c => mul_pos (mul_pos (d a) (d b)) (d c)
  have dot : ∀ a b : ℝ × ℝ × ℝ, ⟪vec l m w a, vec l m w b⟫ = L.dot a b := fun a b => chordU_inner M a b
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ L.dot (z + ε • t + ε ^ 2 • v) t := by
    have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < orient N δ (r i) (r (i + 1)) j (z + ε • t + ε ^ 2 • v) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h1 =>
        eventually_imp_distrib_left.2 fun h2 => ?_
      filter_upwards [eventually_lex (edge i j h1 h2)] with ε h
      refine h.trans_eq ?_
      simp only [orient, det3c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    filter_upwards [E] with ε h
    set u := z + ε • t + ε ^ 2 • v with hu
    have turnu : ∀ i : Fin (n + 3), 0 < orient N δ (r i) (r (i + 1)) (r (i + 2)) u := by
      intro i
      have e : i + 2 = i + 1 + 1 := by
        rw [add_assoc]
        congr 1
      refine h i (r (i + 2)) (fun k => ?_) (fun k => ?_)
      · have k' := inj k
        rw [add_eq_left, Fin.ext_iff, Fin.val_two, Fin.val_zero] at k'
        exact two_ne_zero k'
      · have k' := inj k
        rw [e, add_eq_left, Fin.ext_iff, Fin.val_one, Fin.val_zero] at k'
        exact one_ne_zero k'
    have u0 : vec l m w u ≠ 0 := by
      intro k
      have p := turnu 0
      have e := first_turn (N := N) d (r 0) (r (0 + 1)) (r (0 + 2)) u
      have f := det3_vec l m w ((δ (r (0 + 1)))⁻¹ • N (r (0 + 1)) - (δ (r 0))⁻¹ • N (r 0))
        ((δ (r (0 + 2)))⁻¹ • N (r (0 + 2)) - (δ (r 0))⁻¹ • N (r 0)) u
      have z0 : ∀ a b : ℝ³, det3 a b 0 = 0 := fun a b => by simp [det3]
      rw [k, z0, e] at f
      exact mul_ne_zero (div_pos p (prod _ _ _)).ne' σ0 f.symm
    have O : HasOutline x (vec l m w u) r := by
      refine EdgeRow.outline_of_sign (σ := σ) u0 fun i j h1 h2 => ?_
      have e : LeverPentagon.S x (vec l m w u) (r i) (r (i + 1)) j =
          orient N δ (r i) (r (i + 1)) j u / (δ (r i) * δ (r (i + 1)) * δ j) * σ := by
        unfold LeverPentagon.S
        rw [diff, diff, det3_vec, first_turn d]
      rw [e]
      refine (mul_pos σ2 (div_pos (h i j h1 h2) (prod (r i) (r (i + 1)) j))).trans_eq ?_
      ring
    rw [← dot]
    refine outline_row hN r inj O fun i => ?_
    rw [diff, diff, det3_vec, det3_vec, second_turn d, second_turn d]
    refine (mul_nonneg σ2.le (mul_nonneg (div_nonneg (turnu i).le (prod (r i) (r (i + 1)) (r (i + 2))).le)
      (div_nonneg (turn i) (prod (r i) (r (i + 1)) (r (i + 2))).le))).trans_eq ?_
    ring
  have c : Continuous fun ε : ℝ => L.dot (z + ε • t + ε ^ 2 • v) t := by
    unfold Letters.dot
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    fun_prop
  have lim : Tendsto (fun ε : ℝ => L.dot (z + ε • t + ε ^ 2 • v) t) (𝓝[>] 0) (𝓝 (L.dot z t)) := by
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  exact ge_of_tendsto lim key

/-! ### The corners of the solid -/

/-- The ratios of the numbers of the caps. -/
structure Par (p q r s t k e1 e2 e3 : ℝ) : Prop where
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  t0 : 0 < t
  tq : t < q
  q1 : q < 1
  r0 : 0 < r
  r1 : r < 1
  tT : t < k * r
  k0 : 0 < k
  D1 : 1 < p + q
  e10 : 0 ≤ e1
  e11 : e1 < 1
  e20 : 0 ≤ e2
  e21 : e2 < 1
  e30 : 0 < e3
  e31 : e3 < 1

/-- The numerators of the corners in `l`, `m`, `w`. -/
def N (p q r s k t : ℝ) : Fin 7 → ℝ × ℝ × ℝ := ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, k, -t), (-1, p, q), (1, -s, s * r)]

/-- The denominators of the corners. -/
def dl (p q r s k t e1 e2 e3 : ℝ) : Fin 7 → ℝ := ![1, 1, 1, 1, 1 + k - t * e3, p + q - e1, 1 - s * e2 + s * r]

def Coords (x : Fin 7 → ℝ³) (p q r s t k e1 e2 e3 : ℝ) : Prop :=
  ∀ i, dl p q r s k t e1 e2 e3 i • (x i - x 0) = vec (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (N p q r s k t i)

theorem Par.dl_pos {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3) : ∀ i, 0 < dl p q r s k t e1 e2 e3 i := by
  have h4 : 0 < 1 + k - t * e3 := by linarith [mul_lt_of_lt_one_right H.t0 H.e31, H.tq, H.q1, H.k0]
  have h5 : 0 < p + q - e1 := by linarith [H.D1, H.e11]
  have h6 : 0 < 1 - s * e2 + s * r := by
    linarith [mul_lt_of_lt_one_right H.s0 H.e21, H.sp, H.p1, mul_pos H.s0 H.r0]
  intro i
  fin_cases i
  exacts [one_pos, one_pos, one_pos, one_pos, h4, h5, h6]

/-- The two views and the directions of the perturbations. -/
def zJ (r e1 : ℝ) : ℝ × ℝ × ℝ := (1 - r, -e1, r * e1)
def tJ : ℝ × ℝ × ℝ := (1, 0, 0)
def vJ : ℝ × ℝ × ℝ := (0, 0, -1)
def zH (p e3 : ℝ) : ℝ × ℝ × ℝ := (-e3, p * e3, 1 - p)
def tH : ℝ × ℝ × ℝ := (0, 0, 1)
def aH : ℝ × ℝ × ℝ := (-1, 0, 0)
def aL : ℝ × ℝ × ℝ := (1, 0, 0)

/-! ### Signs of the factors -/

section

variable {p q r s t k e1 e2 e3 : ℝ}

theorem f0 (H : Par p q r s t k e1 e2 e3) :
    0 ≤ e1 := H.e10

theorem f0_J (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    0 < e1 := (mul_pos H.s0 (sub_pos.2 H.r1)).trans he

theorem f1 (H : Par p q r s t k e1 e2 e3) :
    0 < r := H.r0

theorem f10_aN (_H : Par p q r s t k e1 e2 e3) (aN : 1 - r - e1 + e1 * e3 * r < 0) :
    0 < -e1*e3*r + e1 + r - 1 := by linarith

theorem f10_aP (_H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    0 ≤ e1*e3*r - e1 - r + 1 := by linarith

theorem f11 (H : Par p q r s t k e1 e2 e3) :
    0 < e3 := H.e30

theorem f12 (H : Par p q r s t k e1 e2 e3) :
    0 < e1*r - q*r + q := by linarith [mul_nonneg H.e10 H.r0.le, mul_pos (H.t0.trans H.tq) (sub_pos.2 H.r1)]

theorem f13 (H : Par p q r s t k e1 e2 e3) :
    0 < q := H.t0.trans H.tq

theorem f14 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 + q + 1 := by linarith [H.t0, H.tq, H.e11]

theorem f15 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1*e2 + e1*r - r + 1 := by linarith [mul_pos (sub_pos.2 H.r1) (sub_pos.2 H.e11), mul_nonneg H.e10 (sub_pos.2 H.e21).le]

theorem f16 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2 + r + 1 := by linarith [H.r0, H.e21]

theorem f17 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 - e3*t + t + 1 := by linarith [mul_pos H.t0 (sub_pos.2 H.e31), H.e11]

theorem f18 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1*t - e3*q*t + q*t + q := by
        linarith [mul_pos (mul_pos (H.t0.trans H.tq) H.t0) (sub_pos.2 H.e31), mul_le_of_le_one_left H.t0.le H.e11.le, H.tq]

theorem f19 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 - e3*t + q + 1 := by linarith [mul_pos H.t0 (sub_pos.2 H.e31), H.e11, H.tq]

theorem f2 (H : Par p q r s t k e1 e2 e3) :
    0 < k*r - t := by linarith [H.tT]

theorem f20 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 - e2*s + s + 1 := by linarith [mul_pos H.s0 (sub_pos.2 H.e21), H.e11]

theorem f21 (H : Par p q r s t k e1 e2 e3) :
    0 < e1*r*s - e2*q*s + q*s + q := by
        linarith [mul_nonneg (mul_nonneg H.e10 H.r0.le) H.s0.le, mul_pos (mul_pos (H.t0.trans H.tq) H.s0) (sub_pos.2 H.e21), H.t0, H.tq]

theorem f22 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 - e2*s + q + r*s + s + 1 := by linarith [mul_pos H.s0 (sub_pos.2 H.e21), H.e11, H.t0, H.tq, mul_pos H.r0 H.s0]

theorem f23_wN (_H : Par p q r s t k e1 e2 e3) (wN : p * (1 - r) - e1 < 0) :
    0 < e1 + p*r - p := by linarith

theorem f23_wP (_H : Par p q r s t k e1 e2 e3) (wP : 0 ≤ p * (1 - r) - e1) :
    0 ≤ -e1 - p*r + p := by linarith

theorem f24 (H : Par p q r s t k e1 e2 e3) :
    0 < e1*k*r + e1*p*r + e1*q - e1*t - k*q*r + k*q - p*r*t + p*t := by
        linarith [mul_pos H.k0 (add_pos_of_nonneg_of_pos (mul_nonneg H.e10 H.r0.le) (mul_pos (H.t0.trans H.tq) (sub_pos.2 H.r1))),
          mul_nonneg H.e10 (show 0 ≤ p * r + q - t by
          linarith [mul_pos (H.s0.trans H.sp) H.r0, H.tq]), mul_pos (mul_pos (H.s0.trans H.sp) H.t0) (sub_pos.2 H.r1)]

theorem f25 (H : Par p q r s t k e1 e2 e3) :
    0 < k*q + p*t := add_pos (mul_pos H.k0 (H.t0.trans H.tq)) (mul_pos (H.s0.trans H.sp) H.t0)

theorem f26 (H : Par p q r s t k e1 e2 e3) :
    0 < k + p := add_pos H.k0 (H.s0.trans H.sp)

theorem f27_he (_H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    0 < e1 + r*s - s := by linarith

theorem f28 (H : Par p q r s t k e1 e2 e3) :
    0 < p - s := sub_pos.2 H.sp

theorem f29 (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    0 < e1*e3*t + e1*k*r - e1*k - e1*t - k*r + k := by
  have e0 : 0 ≤ e1 * e3 := mul_nonneg H.e10 H.e30.le
  have e1' : 0 < 1 - e1 * e3 := by linarith [mul_le_of_le_one_right H.e10 H.e31.le, H.e11]
  have a : r * (1 - e1 * e3) ≤ 1 - e1 := by linarith
  have b : e1 * (1 - e3) ≤ (1 - r) * (1 - e1 * e3) := by
    have h := mul_le_mul_of_nonneg_right (show e1 * (1 - e3 * r) ≤ 1 - r by linarith) e1'.le
    have j := mul_nonneg H.e10 (mul_nonneg H.e30.le aP)
    linear_combination h + j
  have c := mul_le_mul_of_nonneg_left a (mul_nonneg H.k0.le (sub_pos.2 H.r1).le)
  have d := mul_lt_mul_of_pos_right H.tT (mul_pos (sub_pos.2 H.r1) e1')
  have f := mul_le_mul_of_nonneg_left b H.t0.le
  linear_combination c + d + f

theorem f3 (H : Par p q r s t k e1 e2 e3) :
    0 < k := H.k0

theorem f30 (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    0 < -e1 ^ 2*k*r + e1 ^ 2*t + e1*e3*p*r*t + e1*e3*q*t + e1*k*q*r - e1*k*q + e1*k*r - e1*p*t - e1*q*t - e1*t - k*q*r + k*q - p*r*t + p*t := by
  have q0 := H.t0.trans H.tq
  have p0 := H.s0.trans H.sp
  have h : 0 < (k * r - t) * ((1 - e1) * (q * (1 - r) + e1 * r)) :=
    mul_pos (sub_pos.2 H.tT) (mul_pos (sub_pos.2 H.e11) (add_pos_of_pos_of_nonneg (mul_pos q0 (sub_pos.2 H.r1)) (mul_nonneg H.e10 H.r0.le)))
  have j := mul_nonneg (mul_nonneg H.t0.le (add_pos q0 (mul_pos H.r0 p0)).le) aP
  refine pos_of_mul_pos_right (a := r) ?_ H.r0.le
  linear_combination h + j

theorem f31 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1*k + e3*p*t + k*q + k := by
        linarith [mul_pos H.k0 (show 0 < 1 - e1 + q by linarith [H.e11, H.t0, H.tq]), mul_pos (mul_pos H.e30 (H.s0.trans H.sp)) H.t0]

theorem f32 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2*k - e3*t + k*r + k := by linarith [mul_pos H.k0 (sub_pos.2 H.e21), H.tT, mul_lt_of_lt_one_left H.t0 H.e31]

theorem f33 (H : Par p q r s t k e1 e2 e3) :
    0 < e1*r - r*t + t := by linarith [mul_nonneg H.e10 H.r0.le, mul_pos H.t0 (sub_pos.2 H.r1)]

theorem f34 (H : Par p q r s t k e1 e2 e3) :
    0 < -e3*t + t + 1 := by linarith [mul_pos H.t0 (sub_pos.2 H.e31)]

theorem f35 (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    0 < -e1*e2*r*s + e1*e3*r*t + e1*r ^ 2*s - e1*t + e2*r*s*t - e2*s*t + e3*r ^ 2*s*t - e3*r*s*t - r ^ 2*s*t - r ^ 2*s + r*s - r*t + s*t + t := by
  have a : 0 < 1 - r + e1 * r - e1 * e2 := by
    linarith [mul_pos (sub_pos.2 H.r1) (sub_pos.2 H.e11), mul_nonneg H.e10 (sub_pos.2 H.e21).le]
  have b : 0 ≤ 1 - e2 + r * (1 - e3) := add_nonneg (sub_pos.2 H.e21).le (mul_pos H.r0 (sub_pos.2 H.e31)).le
  have c := mul_pos (mul_pos H.r0 H.s0) a
  have d := mul_nonneg H.t0.le (add_nonneg aP (mul_nonneg (mul_nonneg (sub_pos.2 H.r1).le H.s0.le) b))
  linear_combination c + d

theorem f36 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2*s*t - e3*r*s*t + r*s*t + r*s + s*t + t := by
        linarith [mul_pos (mul_pos H.s0 H.t0) (sub_pos.2 H.e21), mul_pos (mul_pos (mul_pos H.r0 H.s0) H.t0) (sub_pos.2 H.e31), mul_pos H.r0 H.s0,
          H.t0]

theorem f37 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2*s + e3*t + r*s + s := by linarith [mul_pos H.s0 (sub_pos.2 H.e21), mul_pos H.e30 H.t0, mul_pos H.r0 H.s0]

theorem f38 (H : Par p q r s t k e1 e2 e3) :
    0 < e1*k - e3*p*t + p*t + p := by linarith [mul_nonneg H.e10 H.k0.le, mul_pos (mul_pos (H.s0.trans H.sp) H.t0) (sub_pos.2 H.e31), H.s0, H.sp]

theorem f39 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1*s - e2*p*s + p*s + p := by
        linarith [mul_pos (mul_pos (H.s0.trans H.sp) H.s0) (sub_pos.2 H.e21), mul_le_of_le_one_left H.s0.le H.e11.le, H.sp]

theorem f4 (H : Par p q r s t k e1 e2 e3) :
    0 < p*r + q := add_pos (mul_pos (H.s0.trans H.sp) H.r0) (H.t0.trans H.tq)

theorem f40 (H : Par p q r s t k e1 e2 e3) :
    0 < e1 - k*r + k := by linarith [H.e10, mul_pos H.k0 (sub_pos.2 H.r1)]

theorem f41_gN (_H : Par p q r s t k e1 e2 e3) (gN : 1 - p - e3 * (1 - e2 * p) < 0) :
    0 < -e2*e3*p + e3 + p - 1 := by linarith

theorem f41_gP (_H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    0 ≤ e2*e3*p - e3 - p + 1 := by linarith

theorem f42 (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    0 < e2*e3*s + e3*p - e3*s - e3 - p + 1 := by linarith [mul_pos (mul_pos H.e30 (sub_pos.2 H.sp)) (sub_pos.2 H.e21)]

theorem f43 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2*s + s + 1 := by linarith [mul_pos H.s0 (sub_pos.2 H.e21)]

theorem f44 (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    0 < e2*e3*k*s + e2*e3*p*s - e3 ^ 2*p*t + e3 ^ 2*s*t + e3*k*p - e3*k*s - e3*k + e3*p*t - e3*s*t - e3*s - k*p + k - p*s + s := by
  have m0 : 0 ≤ 1 - p - e3 * (1 - p + s * (1 - e2)) := by
    linarith [mul_pos (mul_pos H.e30 (sub_pos.2 H.sp)) (sub_pos.2 H.e21)]
  have a := mul_nonneg H.k0.le m0
  have b := mul_nonneg H.s0.le gP
  have c := mul_pos (mul_pos (mul_pos H.e30 H.t0) (sub_pos.2 H.sp)) (sub_pos.2 H.e31)
  linear_combination a + b + c

theorem f45 (H : Par p q r s t k e1 e2 e3) :
    0 < k + s := add_pos H.k0 H.s0

theorem f46 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2*k*s - e3*s*t + k*s + k + s*t + s := by
        linarith [mul_pos (mul_pos H.k0 H.s0) (sub_pos.2 H.e21), mul_pos (mul_pos H.s0 H.t0) (sub_pos.2 H.e31), H.k0, H.s0]

theorem f47 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1*e3 + e3*p - p + 1 := by linarith [mul_pos (sub_pos.2 H.p1) (sub_pos.2 H.e31), mul_pos H.e30 (sub_pos.2 H.e11)]

theorem f48 (H : Par p q r s t k e1 e2 e3) :
    0 < e3*p*r - p + 1 := by linarith [mul_pos (mul_pos H.e30 (H.s0.trans H.sp)) H.r0, H.p1]

theorem f49 (H : Par p q r s t k e1 e2 e3) :
    0 < -e2 - e3*r + r + 1 := by linarith [mul_pos H.r0 (sub_pos.2 H.e31), H.e21]

theorem f5 (H : Par p q r s t k e1 e2 e3) :
    0 < p := H.s0.trans H.sp

theorem f50 (H : Par p q r s t k e1 e2 e3) :
    0 < 1 - p := sub_pos.2 H.p1

theorem f51 (H : Par p q r s t k e1 e2 e3) :
    0 < e3*p*t - k*p + k := by linarith [mul_pos H.k0 (sub_pos.2 H.p1), mul_pos (mul_pos H.e30 (H.s0.trans H.sp)) H.t0]

theorem f52 (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    0 < -e1*e3*p*r + e1*p - e1 + e2*e3*p*q + e2*p ^ 2 - e2*p + e3*p ^ 2*r - e3*q - p ^ 2*r - p ^ 2 - p*q + p*r + q + 1 := by
  have p0 := H.s0.trans H.sp
  have a := mul_pos (sub_pos.2 H.e11) (add_pos (sub_pos.2 H.p1) (mul_pos (mul_pos H.e30 p0) H.r0))
  have b := mul_pos (mul_pos (sub_pos.2 H.p1) p0) (add_pos (sub_pos.2 H.e21) (mul_pos H.r0 (sub_pos.2 H.e31)))
  have c := mul_nonneg (H.t0.trans H.tq).le gP
  linear_combination a + b + c

theorem f53 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 - e2*p + p*r + p + q + 1 := by linarith [H.e11, mul_pos (H.s0.trans H.sp) (sub_pos.2 H.e21), mul_pos (H.s0.trans H.sp) H.r0, H.t0, H.tq]

theorem f54 (H : Par p q r s t k e1 e2 e3) :
    0 < 1 - e3 := sub_pos.2 H.e31

theorem f55 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1 - e3*q + q + 1 := by linarith [H.e11, mul_pos (H.t0.trans H.tq) (sub_pos.2 H.e31)]

theorem f56_bN (_H : Par p q r s t k e1 e2 e3) (bN : 1 - p - e3 * t < 0) :
    0 < e3*t + p - 1 := by linarith

theorem f56_bP (_H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    0 ≤ -e3*t - p + 1 := by linarith

theorem f57_vH (_H : Par p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) :
    0 < e3*q + p - 1 := by linarith

theorem f57_vL (_H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    0 ≤ -e3*q - p + 1 := by linarith

theorem f58 (H : Par p q r s t k e1 e2 e3) :
    0 < e3*r*s - p + 1 := by linarith [mul_pos (mul_pos H.e30 H.r0) H.s0, H.p1]

theorem f59 (H : Par p q r s t k e1 e2 e3) :
    0 < e3*k*r*s + e3*p*r*s + e3*p*t - e3*s*t - k*p + k - p*s + s := by
  have a := mul_pos (sub_pos.2 H.p1) (add_pos H.k0 H.s0)
  have b := mul_pos H.e30 (add_pos (add_pos (mul_pos (mul_pos H.k0 H.r0) H.s0) (mul_pos (mul_pos (H.s0.trans H.sp) H.r0) H.s0))
    (mul_pos (sub_pos.2 H.sp) H.t0))
  linear_combination a + b

theorem f6 (H : Par p q r s t k e1 e2 e3) :
    0 < s := H.s0

theorem f60 (H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    0 < -e1*e3*r*s + e1*p - e1 + e2*e3*q*s + e2*p*s - e2*s + e3*p*q + e3*p*r*s - e3*q*s - e3*q - p*q - p*r*s - p*s - p + q + r*s + s + 1 := by
  have q0 := H.t0.trans H.tq
  have a := mul_pos (sub_pos.2 H.e11) (add_pos (sub_pos.2 H.p1) (mul_pos (mul_pos H.e30 H.r0) H.s0))
  have b := mul_pos (mul_pos (sub_pos.2 H.p1) (add_pos q0 (mul_pos H.r0 H.s0))) (sub_pos.2 H.e31)
  have c := mul_nonneg (mul_nonneg H.s0.le (sub_pos.2 H.e21).le) (sub_nonneg.2 vL)
  linear_combination a + b + c

theorem f61 (H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    0 < -e1*e3*k*r*s - e1*e3*p*r*s - e1*e3*p*t + e1*e3*s*t + e1*k*p - e1*k + e1*p*s - e1*s + e2*e3*k*q*s + e2*e3*p*q*s + e2*k*p*s - e2*k*s + e2*p ^
        2*s - e2*p*s - e3 ^ 2*p*q*t + e3 ^ 2*q*s*t + e3*k*p*q + e3*k*p*r*s - e3*k*q*s - e3*k*q + e3*p ^ 2*r*s + e3*p*q*t + e3*p*t - e3*q*s*t - e3*q*s
        - e3*s*t - k*p*q - k*p*r*s - k*p*s - k*p + k*q + k*r*s + k*s + k - p ^ 2*r*s - p ^ 2*s - p*q*s + p*r*s + q*s + s := by
  have q0 := H.t0.trans H.tq
  have p0 := H.s0.trans H.sp
  have δ0 : 0 ≤ 1 - p - e3 * q := sub_nonneg.2 vL
  have K : 0 < (1 - p) * (k + s) + e3 * (k * r * s + p * r * s + (p - s) * t) :=
    add_pos (mul_pos (sub_pos.2 H.p1) (add_pos H.k0 H.s0)) (mul_pos H.e30
      (add_pos (add_pos (mul_pos (mul_pos H.k0 H.r0) H.s0) (mul_pos (mul_pos p0 H.r0) H.s0)) (mul_pos (sub_pos.2 H.sp) H.t0)))
  have a := mul_pos (mul_pos (mul_pos H.k0 (sub_pos.2 H.p1)) (add_pos q0 (mul_pos H.r0 H.s0))) (sub_pos.2 H.e31)
  have b := mul_nonneg (mul_nonneg (mul_nonneg H.k0.le H.s0.le) (sub_pos.2 H.e21).le) δ0
  have c := mul_pos (mul_pos (mul_pos (mul_pos H.e30 q0) H.t0) (sub_pos.2 H.sp)) (sub_pos.2 H.e31)
  have e2p : 0 ≤ 1 - e2 * p := by linarith [mul_le_of_le_one_left p0.le H.e21.le, H.p1]
  have d := mul_nonneg H.s0.le (add_nonneg (mul_nonneg δ0 e2p) (mul_nonneg (sub_pos.2 H.p1).le
    (add_nonneg (sub_pos.2 H.D1).le (mul_nonneg (mul_nonneg p0.le H.r0.le) (sub_pos.2 H.e31).le))))
  have f := mul_pos (sub_pos.2 H.e11) K
  linear_combination a + b + c + d + f

theorem f62 (H : Par p q r s t k e1 e2 e3) :
    0 < -e1*k - e1*s - e2*k*s - e2*p*s + e3*p*t - e3*s*t + k*q + k*r*s + k*s + k + p*r*s + p*s + q*s + s := by
  have q0 := H.t0.trans H.tq
  have p0 := H.s0.trans H.sp
  have a := mul_pos H.k0 (show 0 < q + r * s + (1 - e1) + s * (1 - e2) by
    linarith [mul_pos H.r0 H.s0, H.e11, mul_pos H.s0 (sub_pos.2 H.e21)])
  have b := mul_pos H.s0 (sub_pos.2 H.e11)
  have c := mul_pos (mul_pos p0 H.s0) (sub_pos.2 H.e21)
  have d := mul_pos (mul_pos H.e30 H.t0) (sub_pos.2 H.sp)
  have f := mul_pos (mul_pos p0 H.r0) H.s0
  have g := mul_pos q0 H.s0
  linear_combination a + b + c + d + f + g

theorem f63 (H : Par p q r s t k e1 e2 e3) :
    0 < e1*k*r*s - e1*s*t - e2*k*q*s - e2*p*s*t - e3*p*r*s*t - e3*q*s*t + k*q*s + k*q + p*r*s*t + p*r*s + p*s*t + p*t + q*s*t + q*s := by
  have q0 := H.t0.trans H.tq
  have p0 := H.s0.trans H.sp
  have a := mul_nonneg (mul_nonneg H.e10 H.s0.le) (sub_pos.2 H.tT).le
  have b := mul_pos (mul_pos (mul_pos H.k0 q0) H.s0) (sub_pos.2 H.e21)
  have c := mul_pos H.k0 q0
  have d := mul_pos (mul_pos (mul_pos p0 H.s0) H.t0) (sub_pos.2 H.e21)
  have f := mul_pos (mul_pos (mul_pos (mul_pos p0 H.r0) H.s0) H.t0) (sub_pos.2 H.e31)
  have g := mul_pos (mul_pos (mul_pos q0 H.s0) H.t0) (sub_pos.2 H.e31)
  have h := mul_pos (mul_pos p0 H.r0) H.s0
  have i := mul_pos p0 H.t0
  have j := mul_pos q0 H.s0
  linear_combination a + b + c + d + f + g + h + i + j

theorem f7 (H : Par p q r s t k e1 e2 e3) :
    0 < 1 - e1 := sub_pos.2 H.e11

theorem f8 (H : Par p q r s t k e1 e2 e3) :
    0 < 1 - r := sub_pos.2 H.r1

theorem f9 (H : Par p q r s t k e1 e2 e3) :
    0 < t := H.t0

/-! ### The edges of the outlines -/

theorem H_Hw_l_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 3 1 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 1 (zH p e3) = (e3) * (p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f5 H)))

theorem H_Hw_m_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 3 2 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 2 (zH p e3) = (e3) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f11 H))

theorem H_Hw_W_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 3 4 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 4 (zH p e3) = (e3) * (k + p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f26 H)))

theorem H_Hw_L_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 3 5 aH) :=
  lex_third (le_of_eq (by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring)) (le_of_eq (by
      simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 5 aH = (p) by
      simp only [orient, N, dl, det3c, aH, Matrix.cons_val]; ring]; exact (f5 H))

theorem H_Hw_M_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 3 6 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 6 (zH p e3) = (e3) * (p - s) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f28 H)))

theorem H_lW_H_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 (zH p e3) = (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f51 H))

theorem H_lW_H_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 (zH p e3) = (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f51 H))

theorem H_lW_m_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 aH) :=
  lex_second (le_of_eq (by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH = (e3) * (t) by
      simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f9 H)))

theorem H_lW_m_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 aL) :=
  lex_second (le_of_eq (by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH = (e3) * (t) by
      simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f9 H)))

theorem H_lW_w_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 (zH p e3) = (1 - e3) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f54 H) (f51 H)))

theorem H_lW_w_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 (zH p e3) = (1 - e3) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f54 H) (f51 H)))

theorem H_lW_L_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 (zH p e3) = (-e1 - e3*q + q + 1) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f55 H) (f51 H)))

theorem H_lW_L_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 (zH p e3) = (-e1 - e3*q + q + 1) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f55 H) (f51 H)))

theorem H_lW_M_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f49 H) (f6 H)) (f51 H)))

theorem H_lW_M_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f49 H) (f6 H)) (f51 H)))

theorem H_mH_l_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 0 1 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 1 (zH p e3) = (1 - p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f50 H))

theorem H_mH_w_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 0 3 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 3 (zH p e3) = (e3) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f11 H))

theorem H_mH_W_h (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 0 4 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 4 (zH p e3) = (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f56_bP H bP)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 4 tH = 1 by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact one_pos)

theorem H_mH_L_h (H : Par p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 0 5 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 5 (zH p e3) = (e3*q + p - 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f57_vH H vH))

theorem H_mH_M_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 0 6 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 6 (zH p e3) = (e3*r*s - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f58 H))

theorem H_mL_H_l (H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 (zH p e3) = (-e3*q - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f57_vL H vL)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tH = 1 by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact one_pos)

theorem H_mL_l_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 (zH p e3) = (-e1 - e3*q + q + 1) * (1 - p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f55 H) (f50 H)))

theorem H_mL_w_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 (zH p e3) = (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f47 H))

theorem H_mL_W_l (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 (zH p e3) = (-e1 - e3*q + q + 1) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f55 H).le (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 tH = (-e1 - e3*t + q + 1) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f19 H))

theorem H_mL_M_l (H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 (zH p e3) = (-e1*e3*r*s + e1*p - e1 + e2*e3*q*s + e2*p*s - e2*s + e3*p*q +
      e3*p*r*s - e3*q*s - e3*q - p*q - p*r*s - p*s - p + q + r*s + s + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f60 H vL))

theorem H_wl_H_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 (zH p e3) = (e3) * (p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f5 H)))

theorem H_wl_H_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 0 (zH p e3) = (e3) * (p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f5 H)))

theorem H_wl_m_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 (zH p e3) = (1 - e3) * (1 - p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f54 H) (f50 H)))

theorem H_wl_m_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 2 (zH p e3) = (1 - e3) * (1 - p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f54 H) (f50 H)))

theorem H_wl_W_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 (zH p e3) = (1 - e3) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f54 H) (f51 H)))

theorem H_wl_W_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 (zH p e3) = (1 - e3) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f54 H) (f51 H)))

theorem H_wl_L_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 (zH p e3) = (p) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f5 H) (f47 H)))

theorem H_wl_L_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 5 (zH p e3) = (p) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f5 H) (f47 H)))

theorem H_wl_M_h (H : Par p q r s t k e1 e2 e3) (gN : 1 - p - e3 * (1 - e2 * p) < 0) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 (zH p e3) = (s) * (-e2*e3*p + e3 + p - 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f6 H) (f41_gN H gN)))

theorem H_wl_M_l (H : Par p q r s t k e1 e2 e3) (gN : 1 - p - e3 * (1 - e2 * p) < 0) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 6 (zH p e3) = (s) * (-e2*e3*p + e3 + p - 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f6 H) (f41_gN H gN)))

theorem H_wM_H_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 (zH p e3) = (e3) * (p - s) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f28 H)))

theorem H_wM_H_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 0 (zH p e3) = (e3) * (p - s) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f28 H)))

theorem H_wM_l_h (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 (zH p e3) = (s) * (e2*e3*p - e3 - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f6 H).le (f41_gP H gP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH = (s) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f6 H))

theorem H_wM_l_l (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 (zH p e3) = (s) * (e2*e3*p - e3 - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f6 H).le (f41_gP H gP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH = (s) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f6 H))

theorem H_wM_m_h (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 (zH p e3) = (e2*e3*s + e3*p - e3*s - e3 - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f42 H gP))

theorem H_wM_m_l (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 2 (zH p e3) = (e2*e3*s + e3*p - e3*s - e3 - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f42 H gP))

theorem H_wM_W_h (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 (zH p e3) = (e2*e3*k*s + e2*e3*p*s - e3^2*p*t + e3^2*s*t + e3*k*p - e3*k*s -
      e3*k + e3*p*t - e3*s*t - e3*s - k*p + k - p*s + s) by simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f44 H gP))

theorem H_wM_W_l (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 4 (zH p e3) = (e2*e3*k*s + e2*e3*p*s - e3^2*p*t + e3^2*s*t + e3*k*p - e3*k*s -
      e3*k + e3*p*t - e3*s*t - e3*s - k*p + k - p*s + s) by simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f44 H gP))

theorem H_wM_L_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 (zH p e3) = (p - s) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f28 H) (f47 H)))

theorem H_wM_L_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 5 (zH p e3) = (p - s) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f28 H) (f47 H)))

theorem H_WH_l_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 0 1 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 1 (zH p e3) = (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f51 H))

theorem H_WH_m_h (H : Par p q r s t k e1 e2 e3) (bN : 1 - p - e3 * t < 0) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 0 2 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 2 (zH p e3) = (e3*t + p - 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f56_bN H bN))

theorem H_WH_w_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 0 3 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 3 (zH p e3) = (e3) * (k + p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f26 H)))

theorem H_WH_L_h (H : Par p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 0 5 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 5 (zH p e3) = (e3*q + p - 1) * (k + p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f57_vH H vH) (f26 H)))

theorem H_WH_M_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 0 6 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 6 (zH p e3) = (e3*k*r*s + e3*p*r*s + e3*p*t - e3*s*t - k*p + k - p*s + s) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f59 H))

theorem H_Wm_H_h (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 (zH p e3) = (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f56_bP H bP)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH = 1 by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact one_pos)

theorem H_Wm_H_l (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 (zH p e3) = (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f56_bP H bP)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH = 1 by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact one_pos)

theorem H_Wm_l_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 aH) :=
  lex_second (le_of_eq (by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 tH = (e3) * (t) by
      simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f9 H)))

theorem H_Wm_l_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 aL) :=
  lex_second (le_of_eq (by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 tH = (e3) * (t) by
      simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (mul_pos (f11 H) (f9 H)))

theorem H_Wm_w_h (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 (zH p e3) = (1 - e3) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f54 H).le (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 tH = 1 by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact one_pos)

theorem H_Wm_w_l (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 (zH p e3) = (1 - e3) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f54 H).le (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 tH = 1 by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact one_pos)

theorem H_Wm_L_h (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 (zH p e3) = (-e1 - e3*q + q + 1) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f55 H).le (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH = (-e1 - e3*t + q + 1) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f19 H))

theorem H_Wm_L_l (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 (zH p e3) = (-e1 - e3*q + q + 1) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f55 H).le (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH = (-e1 - e3*t + q + 1) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f19 H))

theorem H_Wm_M_h (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (mul_nonneg (f49 H).le (f6 H).le) (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 tH = (-e2*s + e3*t + r*s + s) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f37 H))

theorem H_Wm_M_l (H : Par p q r s t k e1 e2 e3) (bP : 0 ≤ 1 - p - e3 * t) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (-e3*t - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (mul_nonneg (f49 H).le (f6 H).le) (f56_bP H bP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 tH = (-e2*s + e3*t + r*s + s) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f37 H))

theorem H_WL_H_l (H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 5 0 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 0 (zH p e3) = (-e3*q - p + 1) * (k + p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f57_vL H vL) (f26 H).le)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 0 tH = (k + p) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f26 H))

theorem H_WL_l_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 5 1 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 1 (zH p e3) = (-e1 - e3*q + q + 1) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f55 H) (f51 H)))

theorem H_WL_m_l (H : Par p q r s t k e1 e2 e3) (bN : 1 - p - e3 * t < 0) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 5 2 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 2 (zH p e3) = (-e1 - e3*q + q + 1) * (e3*t + p - 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f55 H) (f56_bN H bN)))

theorem H_WL_w_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 (zH p e3) = (k + p) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f26 H) (f47 H)))

theorem H_WL_M_l (H : Par p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 5 6 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 6 (zH p e3) = (-e1*e3*k*r*s - e1*e3*p*r*s - e1*e3*p*t + e1*e3*s*t + e1*k*p - e1*k
      + e1*p*s - e1*s + e2*e3*k*q*s + e2*e3*p*q*s + e2*k*p*s - e2*k*s + e2*p^2*s - e2*p*s - e3^2*p*q*t + e3^2*q*s*t + e3*k*p*q + e3*k*p*r*s - e3*k*q*s
      - e3*k*q + e3*p^2*r*s + e3*p*q*t + e3*p*t - e3*q*s*t - e3*q*s - e3*s*t - k*p*q - k*p*r*s - k*p*s - k*p + k*q + k*r*s + k*s + k - p^2*r*s - p^2*s
      - p*q*s + p*r*s + q*s + s) by simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f61 H vL))

theorem H_Lw_H_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 aL) :=
  lex_third (le_of_eq (by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring)) (le_of_eq (by
      simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 aL = (p) by
      simp only [orient, N, dl, det3c, aL, Matrix.cons_val]; ring]; exact (f5 H))

theorem H_Lw_l_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 (zH p e3) = (p) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f5 H) (f47 H)))

theorem H_Lw_m_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 (zH p e3) = (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (f47 H))

theorem H_Lw_W_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 (zH p e3) = (k + p) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f26 H) (f47 H)))

theorem H_Lw_M_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 (zH p e3) = (p - s) * (-e1*e3 + e3*p - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f28 H) (f47 H)))

theorem H_Ml_H_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 (zH p e3) = (s) * (e3*p*r - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f6 H) (f48 H)))

theorem H_Ml_H_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 0 (zH p e3) = (s) * (e3*p*r - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f6 H) (f48 H)))

theorem H_Ml_m_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (1 - p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f49 H) (f6 H)) (f50 H)))

theorem H_Ml_m_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 2 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (1 - p) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f49 H) (f6 H)) (f50 H)))

theorem H_Ml_w_h (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 aH) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 (zH p e3) = (s) * (e2*e3*p - e3 - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f6 H).le (f41_gP H gP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 tH = (s) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f6 H))

theorem H_Ml_w_l (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 aL) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 (zH p e3) = (s) * (e2*e3*p - e3 - p + 1) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_nonneg (f6 H).le (f41_gP H gP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 3 tH = (s) by
        simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]; exact (f6 H))

theorem H_Ml_W_h (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f49 H) (f6 H)) (f51 H)))

theorem H_Ml_W_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 (zH p e3) = (-e2 - e3*r + r + 1) * (s) * (e3*p*t - k*p + k) by
      simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f49 H) (f6 H)) (f51 H)))

theorem H_Ml_L_h (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 aH) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 (zH p e3) = (s) * (-e1*e3*p*r + e1*p - e1 + e2*e3*p*q + e2*p^2 - e2*p + e3*p^2*r
      - e3*q - p^2*r - p^2 - p*q + p*r + q + 1) by simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f6 H) (f52 H gP)))

theorem H_Ml_L_l (H : Par p q r s t k e1 e2 e3) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 (zH p e3)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 tH) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 aL) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 5 (zH p e3) = (s) * (-e1*e3*p*r + e1*p - e1 + e2*e3*p*q + e2*p^2 - e2*p + e3*p^2*r
      - e3*q - p^2*r - p^2 - p*q + p*r + q + 1) by simp only [orient, N, dl, det3c, zH, Matrix.cons_val]; ring]; exact (mul_pos (f6 H) (f52 H gP)))

theorem J_Hl_m (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 2 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 2 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 1 2 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 2 (zJ r e1) = (e1) * (r) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f0_J H he) (f1 H)))

theorem J_Hl_w (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 3 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 3 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 1 3 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 3 (zJ r e1) = (e1) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f0_J H he))

theorem J_Hl_W (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 4 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 4 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 1 4 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 4 (zJ r e1) = (e1) * (k*r - t) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f0_J H he) (f2 H)))

theorem J_Hl_L (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 5 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 5 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 1 5 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 5 (zJ r e1) = (e1) * (p*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f0_J H he) (f4 H)))

theorem J_Hl_M (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 0 1 6 vJ) :=
  lex_third (le_of_eq (by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring)) (le_of_eq (by
      simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 6 vJ = (s) by
      simp only [orient, N, dl, det3c, vJ, Matrix.cons_val]; ring]; exact (f6 H))

theorem J_lm_H (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 0 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 0 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 2 0 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 0 (zJ r e1) = (e1) * (r) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f0_J H he) (f1 H)))

theorem J_lm_w (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 3 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 3 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 2 3 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 3 (zJ r e1) = (1 - e1) * (1 - r) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f7 H) (f8 H)))

theorem J_lm_W (H : Par p q r s t k e1 e2 e3) (aN : 1 - r - e1 + e1 * e3 * r < 0) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 4 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 4 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 2 4 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 4 (zJ r e1) = (t) * (-e1*e3*r + e1 + r - 1) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f9 H) (f10_aN H aN)))

theorem J_lm_L (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 (zJ r e1) = (1 - e1) * (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f7 H) (f12 H)))

theorem J_lm_M (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 2 6 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 6 (zJ r e1) = (r) * (s) * (-e1*e2 + e1*r - r + 1) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f1 H) (f6 H)) (f15 H)))

theorem J_lW_H (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 (zJ r e1) = (e1) * (k*r - t) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f0_J H he) (f2 H)))

theorem J_lW_m (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 (zJ r e1) = (t) * (e1*e3*r - e1 - r + 1) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_nonneg (f9 H).le (f10_aP H aP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tJ = (t) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f9 H))

theorem J_lW_w (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 3 (zJ r e1) = (e1*e3*t + e1*k*r - e1*k - e1*t - k*r + k) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f29 H aP))

theorem J_lW_L (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 (zJ r e1) = (-e1^2*k*r + e1^2*t + e1*e3*p*r*t + e1*e3*q*t + e1*k*q*r - e1*k*q +
      e1*k*r - e1*p*t - e1*q*t - e1*t - k*q*r + k*q - p*r*t + p*t) by simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f30 H aP))

theorem J_lW_M (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 6 (zJ r e1) = (s) * (-e1*e2 + e1*r - r + 1) * (k*r - t) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (mul_pos (f6 H) (f15 H)) (f2 H)))

theorem J_mL_H (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 (zJ r e1) = (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f12 H))

theorem J_mL_l (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 1 (zJ r e1) = (1 - e1) * (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f7 H) (f12 H)))

theorem J_mL_w (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 vJ) :=
  lex_second (le_of_eq (by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tJ = (e1) by
      simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f0_J H he))

theorem J_mL_W (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 4 (zJ r e1) = (-e1 - e3*t + t + 1) * (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f17 H) (f12 H)))

theorem J_mL_M (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 6 (zJ r e1) = (-e1 - e2*s + s + 1) * (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f20 H) (f12 H)))

theorem J_wH_l (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 1 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 1 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 0 1 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 1 (zJ r e1) = (e1) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f0_J H he))

theorem J_wH_m (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 2 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 2 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 0 2 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 2 (zJ r e1) = (1 - r) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f8 H))

theorem J_wH_W (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 4 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 4 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 0 4 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 4 (zJ r e1) = (e1 - k*r + k) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f40 H))

theorem J_wH_L (H : Par p q r s t k e1 e2 e3) (wP : 0 ≤ p * (1 - r) - e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 5 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 5 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 0 5 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 5 (zJ r e1) = (-e1 - p*r + p) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f23_wP H wP)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 5 tJ = (p) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f5 H))

theorem J_wH_M (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 3 0 6 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 6 (zJ r e1) = (e1 + r*s - s) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f27_he H he))

theorem J_Wm_H (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 (zJ r e1) = (e1*r - r*t + t) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f33 H))

theorem J_Wm_l (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 (zJ r e1) = (t) * (e1*e3*r - e1 - r + 1) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_nonneg (f9 H).le (f10_aP H aP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 1 tJ = (t) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f9 H))

theorem J_Wm_w (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 3 (zJ r e1) = (-e1 - e3*t + t + 1) * (1 - r) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f17 H) (f8 H)))

theorem J_Wm_L (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 (zJ r e1) = (-e1 - e3*t + t + 1) * (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f17 H) (f12 H)))

theorem J_Wm_M (H : Par p q r s t k e1 e2 e3) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 6 (zJ r e1) = (-e1*e2*r*s + e1*e3*r*t + e1*r^2*s - e1*t + e2*r*s*t - e2*s*t +
      e3*r^2*s*t - e3*r*s*t - r^2*s*t - r^2*s + r*s - r*t + s*t + t) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f35 H aP))

theorem J_LH_l (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 1 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 1 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 0 1 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 1 (zJ r e1) = (e1) * (p*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f0_J H he) (f4 H)))

theorem J_LH_m (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 2 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 2 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 0 2 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 2 (zJ r e1) = (e1*r - q*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f12 H))

theorem J_LH_w (H : Par p q r s t k e1 e2 e3) (wN : p * (1 - r) - e1 < 0) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 3 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 3 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 0 3 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 3 (zJ r e1) = (e1 + p*r - p) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f23_wN H wN))

theorem J_LH_W (H : Par p q r s t k e1 e2 e3) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 4 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 4 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 0 4 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 4 (zJ r e1) = (e1*k*r + e1*p*r + e1*q - e1*t - k*q*r + k*q - p*r*t + p*t) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f24 H))

theorem J_LH_M (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 0 6 vJ) :=
  lex_first (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 6 (zJ r e1) = (e1 + r*s - s) * (p*r + q) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_pos (f27_he H he) (f4 H)))

theorem J_Lw_H (H : Par p q r s t k e1 e2 e3) (wP : 0 ≤ p * (1 - r) - e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 (zJ r e1) = (-e1 - p*r + p) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (f23_wP H wP)) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tJ = (p) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f5 H))

theorem J_Lw_l (H : Par p q r s t k e1 e2 e3) (wP : 0 ≤ p * (1 - r) - e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 (zJ r e1) = (1 - e1) * (-e1 - p*r + p) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_nonneg (f7 H).le (f23_wP H wP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tJ = (p) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f5 H))

theorem J_Lw_m (H : Par p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 vJ) :=
  lex_second (le_of_eq (by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring)) (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 2 tJ = (e1) by
      simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f0_J H he))

theorem J_Lw_W (H : Par p q r s t k e1 e2 e3) (wP : 0 ≤ p * (1 - r) - e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 (zJ r e1) = (-e1 - e3*t + t + 1) * (-e1 - p*r + p) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_nonneg (f17 H).le (f23_wP H wP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 4 tJ = (e1*k - e3*p*t + p*t + p) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f38 H))

theorem J_Lw_M (H : Par p q r s t k e1 e2 e3) (wP : 0 ≤ p * (1 - r) - e1) :
    LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 (zJ r e1)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tJ) (orient (N p
        q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 vJ) :=
  lex_second (by
      rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 (zJ r e1) = (-e1 - e2*s + s + 1) * (-e1 - p*r + p) by
      simp only [orient, N, dl, det3c, zJ, Matrix.cons_val]; ring]; exact (mul_nonneg (f20 H).le (f23_wP H wP))) (by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tJ = (-e1*s - e2*p*s + p*s + p) by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]; exact (f39 H))

end

/-! ### The outlines -/

/-- The outline `HlmL`. -/
theorem outline_JHlmL (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) (aN : 1 - r - e1 + e1 * e3 * r < 0) (wN : p * (1 - r) - e1 < 0) : 0 ≤ L.dot (zJ r e1)
        tJ := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 1) ![0, 1, 2, 5] (by decide) _ _ vJ (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => J_Hl_m H he,
      fun _ _ => J_Hl_w H he,
      fun _ _ => J_Hl_W H he,
      fun _ _ => J_Hl_L H he,
      fun _ _ => J_Hl_M H,
      fun _ _ => J_lm_H H he,
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => J_lm_w H,
      fun _ _ => J_lm_W H aN,
      fun _ _ => J_lm_L H,
      fun _ _ => J_lm_M H,
      fun _ _ => J_mL_H H,
      fun _ _ => J_mL_l H,
      fun h _ => absurd rfl h,
      fun _ _ => J_mL_w H he,
      fun _ _ => J_mL_W H,
      fun _ h => absurd rfl h,
      fun _ _ => J_mL_M H,
      fun _ h => absurd rfl h,
      fun _ _ => J_LH_l H he,
      fun _ _ => J_LH_m H,
      fun _ _ => J_LH_w H wN,
      fun _ _ => J_LH_W H,
      fun h _ => absurd rfl h,
      fun _ _ => J_LH_M H he]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 2 tJ from le_of_eq (by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 tJ = (q) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f13 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tJ = (q) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f13 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 1 tJ from le_of_eq (by
          simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring))]

/-- The outline `HlWmL`. -/
theorem outline_JHlWmL (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) (wN : p * (1 - r) - e1 < 0) : 0 ≤ L.dot (zJ r e1)
        tJ := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![0, 1, 4, 2, 5] (by decide) _ _ vJ (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => J_Hl_m H he,
      fun _ _ => J_Hl_w H he,
      fun _ _ => J_Hl_W H he,
      fun _ _ => J_Hl_L H he,
      fun _ _ => J_Hl_M H,
      fun _ _ => J_lW_H H he,
      fun h _ => absurd rfl h,
      fun _ _ => J_lW_m H aP,
      fun _ _ => J_lW_w H aP,
      fun _ h => absurd rfl h,
      fun _ _ => J_lW_L H aP,
      fun _ _ => J_lW_M H,
      fun _ _ => J_Wm_H H,
      fun _ _ => J_Wm_l H aP,
      fun _ h => absurd rfl h,
      fun _ _ => J_Wm_w H,
      fun h _ => absurd rfl h,
      fun _ _ => J_Wm_L H,
      fun _ _ => J_Wm_M H aP,
      fun _ _ => J_mL_H H,
      fun _ _ => J_mL_l H,
      fun h _ => absurd rfl h,
      fun _ _ => J_mL_w H he,
      fun _ _ => J_mL_W H,
      fun _ h => absurd rfl h,
      fun _ _ => J_mL_M H,
      fun _ h => absurd rfl h,
      fun _ _ => J_LH_l H he,
      fun _ _ => J_LH_m H,
      fun _ _ => J_LH_w H wN,
      fun _ _ => J_LH_W H,
      fun h _ => absurd rfl h,
      fun _ _ => J_LH_M H he]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 4 tJ from le_of_eq (by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tJ = (t) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f9 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tJ = (-e1*t - e3*q*t + q*t + q) by
            simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f18 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 0 tJ = (q) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f13 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 0 1 tJ from le_of_eq (by
          simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring))]

/-- The outline `HlmLw`. -/
theorem outline_JHlmLw (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) (aN : 1 - r - e1 + e1 * e3 * r < 0) (wP : 0 ≤ p * (1 - r) - e1) : 0 ≤ L.dot (zJ r e1)
        tJ := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![0, 1, 2, 5, 3] (by decide) _ _ vJ (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => J_Hl_m H he,
      fun _ _ => J_Hl_w H he,
      fun _ _ => J_Hl_W H he,
      fun _ _ => J_Hl_L H he,
      fun _ _ => J_Hl_M H,
      fun _ _ => J_lm_H H he,
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => J_lm_w H,
      fun _ _ => J_lm_W H aN,
      fun _ _ => J_lm_L H,
      fun _ _ => J_lm_M H,
      fun _ _ => J_mL_H H,
      fun _ _ => J_mL_l H,
      fun h _ => absurd rfl h,
      fun _ _ => J_mL_w H he,
      fun _ _ => J_mL_W H,
      fun _ h => absurd rfl h,
      fun _ _ => J_mL_M H,
      fun _ _ => J_Lw_H H wP,
      fun _ _ => J_Lw_l H wP,
      fun _ _ => J_Lw_m H he,
      fun _ h => absurd rfl h,
      fun _ _ => J_Lw_W H wP,
      fun h _ => absurd rfl h,
      fun _ _ => J_Lw_M H wP,
      fun _ h => absurd rfl h,
      fun _ _ => J_wH_l H he,
      fun _ _ => J_wH_m H,
      fun h _ => absurd rfl h,
      fun _ _ => J_wH_W H,
      fun _ _ => J_wH_L H wP,
      fun _ _ => J_wH_M H he]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 2 tJ from le_of_eq (by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 2 5 tJ = (q) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f13 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tJ = (e1) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f0_J H he).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tJ = (p) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f5 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 1 tJ from le_of_eq (by
          simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring))]

/-- The outline `HlWmLw`. -/
theorem outline_JHlWmLw (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (he : s * (1 - r) < e1) (aP : 0 ≤ 1 - r - e1 + e1 * e3 * r) (wP : 0 ≤ p * (1 - r) - e1) : 0 ≤ L.dot (zJ r e1)
        tJ := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 3) ![0, 1, 4, 2, 5, 3] (by decide) _ _ vJ (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => J_Hl_m H he,
      fun _ _ => J_Hl_w H he,
      fun _ _ => J_Hl_W H he,
      fun _ _ => J_Hl_L H he,
      fun _ _ => J_Hl_M H,
      fun _ _ => J_lW_H H he,
      fun h _ => absurd rfl h,
      fun _ _ => J_lW_m H aP,
      fun _ _ => J_lW_w H aP,
      fun _ h => absurd rfl h,
      fun _ _ => J_lW_L H aP,
      fun _ _ => J_lW_M H,
      fun _ _ => J_Wm_H H,
      fun _ _ => J_Wm_l H aP,
      fun _ h => absurd rfl h,
      fun _ _ => J_Wm_w H,
      fun h _ => absurd rfl h,
      fun _ _ => J_Wm_L H,
      fun _ _ => J_Wm_M H aP,
      fun _ _ => J_mL_H H,
      fun _ _ => J_mL_l H,
      fun h _ => absurd rfl h,
      fun _ _ => J_mL_w H he,
      fun _ _ => J_mL_W H,
      fun _ h => absurd rfl h,
      fun _ _ => J_mL_M H,
      fun _ _ => J_Lw_H H wP,
      fun _ _ => J_Lw_l H wP,
      fun _ _ => J_Lw_m H he,
      fun _ h => absurd rfl h,
      fun _ _ => J_Lw_W H wP,
      fun h _ => absurd rfl h,
      fun _ _ => J_Lw_M H wP,
      fun _ h => absurd rfl h,
      fun _ _ => J_wH_l H he,
      fun _ _ => J_wH_m H,
      fun h _ => absurd rfl h,
      fun _ _ => J_wH_W H,
      fun _ _ => J_wH_L H wP,
      fun _ _ => J_wH_M H he]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 1 4 tJ from le_of_eq (by
        simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tJ = (t) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f9 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tJ = (-e1*t - e3*q*t + q*t + q) by
            simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f18 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tJ = (e1) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f0_J H he).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tJ by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 0 tJ = (p) by simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring]
        exact (f5 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 0 1 tJ from le_of_eq (by
          simp only [orient, N, dl, det3c, tJ, Matrix.cons_val]; ring))]

/-- The outline `wMlWmH`. -/
theorem outline_HwMlWmH (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) (bP : 0 ≤ 1 - p - e3 * t) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 3) ![3, 6, 1, 4, 2, 0] (by decide) _ _ aH (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wM_H_h H,
      fun _ _ => H_wM_l_h H gP,
      fun _ _ => H_wM_m_h H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_wM_W_h H gP,
      fun _ _ => H_wM_L_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_H_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_m_h H,
      fun _ _ => H_Ml_w_h H gP,
      fun _ _ => H_Ml_W_h H,
      fun _ _ => H_Ml_L_h H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_H_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_h H,
      fun _ _ => H_lW_w_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_h H,
      fun _ _ => H_lW_M_h H,
      fun _ _ => H_Wm_H_h H bP,
      fun _ _ => H_Wm_l_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Wm_w_h H bP,
      fun h _ => absurd rfl h,
      fun _ _ => H_Wm_L_h H bP,
      fun _ _ => H_Wm_M_h H bP,
      fun _ h => absurd rfl h,
      fun _ _ => H_mH_l_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_mH_w_h H,
      fun _ _ => H_mH_W_h H bP,
      fun _ _ => H_mH_L_h H vH,
      fun _ _ => H_mH_M_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Hw_l_h H,
      fun _ _ => H_Hw_m_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Hw_W_h H,
      fun _ _ => H_Hw_L_h H,
      fun _ _ => H_Hw_M_h H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH = (s) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f6 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH = (s) * (-e2*k - e3*t + k*r + k) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f6 H) (f32 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH = (e3) * (t) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f11 H) (f9 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH = 1 by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact one_pos.le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 3 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 6 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring))]

/-- The outline `wlWmH`. -/
theorem outline_HwlWmH (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) (bP : 0 ≤ 1 - p - e3 * t) (gN : 1 - p - e3 * (1 - e2 * p) < 0) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![3, 1, 4, 2, 0] (by decide) _ _ aH (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wl_H_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_wl_m_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_wl_W_h H,
      fun _ _ => H_wl_L_h H,
      fun _ _ => H_wl_M_h H gN,
      fun _ _ => H_lW_H_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_h H,
      fun _ _ => H_lW_w_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_h H,
      fun _ _ => H_lW_M_h H,
      fun _ _ => H_Wm_H_h H bP,
      fun _ _ => H_Wm_l_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Wm_w_h H bP,
      fun h _ => absurd rfl h,
      fun _ _ => H_Wm_L_h H bP,
      fun _ _ => H_Wm_M_h H bP,
      fun _ h => absurd rfl h,
      fun _ _ => H_mH_l_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_mH_w_h H,
      fun _ _ => H_mH_W_h H bP,
      fun _ _ => H_mH_L_h H vH,
      fun _ _ => H_mH_M_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Hw_l_h H,
      fun _ _ => H_Hw_m_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Hw_W_h H,
      fun _ _ => H_Hw_L_h H,
      fun _ _ => H_Hw_M_h H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH = (k) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f3 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH = (e3) * (t) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f11 H) (f9 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 0 tH = 1 by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact one_pos.le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 0 3 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 1 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring))]

/-- The outline `wMlWH`. -/
theorem outline_HwMlWH (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) (bN : 1 - p - e3 * t < 0) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![3, 6, 1, 4, 0] (by decide) _ _ aH (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wM_H_h H,
      fun _ _ => H_wM_l_h H gP,
      fun _ _ => H_wM_m_h H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_wM_W_h H gP,
      fun _ _ => H_wM_L_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_H_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_m_h H,
      fun _ _ => H_Ml_w_h H gP,
      fun _ _ => H_Ml_W_h H,
      fun _ _ => H_Ml_L_h H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_H_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_h H,
      fun _ _ => H_lW_w_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_h H,
      fun _ _ => H_lW_M_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_WH_l_h H,
      fun _ _ => H_WH_m_h H bN,
      fun _ _ => H_WH_w_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_WH_L_h H vH,
      fun _ _ => H_WH_M_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Hw_l_h H,
      fun _ _ => H_Hw_m_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Hw_W_h H,
      fun _ _ => H_Hw_L_h H,
      fun _ _ => H_Hw_M_h H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH = (s) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f6 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH = (s) * (-e2*k - e3*t + k*r + k) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f6 H) (f32 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tH = (k) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f3 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 3 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 6 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring))]

/-- The outline `wlWH`. -/
theorem outline_HwlWH (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vH : 1 - p < e3 * q) (bN : 1 - p - e3 * t < 0) (gN : 1 - p - e3 * (1 - e2 * p) < 0) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 1) ![3, 1, 4, 0] (by decide) _ _ aH (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wl_H_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_wl_m_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_wl_W_h H,
      fun _ _ => H_wl_L_h H,
      fun _ _ => H_wl_M_h H gN,
      fun _ _ => H_lW_H_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_h H,
      fun _ _ => H_lW_w_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_h H,
      fun _ _ => H_lW_M_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_WH_l_h H,
      fun _ _ => H_WH_m_h H bN,
      fun _ _ => H_WH_w_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_WH_L_h H vH,
      fun _ _ => H_WH_M_h H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Hw_l_h H,
      fun _ _ => H_Hw_m_h H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Hw_W_h H,
      fun _ _ => H_Hw_L_h H,
      fun _ _ => H_Hw_M_h H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH = (k) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f3 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 0 tH = (k) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f3 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 0 3 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring)),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 0 3 1 tH from le_of_eq (by
          simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring))]

/-- The outline `wMlWmL`. -/
theorem outline_HwMlWmL (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) (bP : 0 ≤ 1 - p - e3 * t) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 3) ![3, 6, 1, 4, 2, 5] (by decide) _ _ aL (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wM_H_l H,
      fun _ _ => H_wM_l_l H gP,
      fun _ _ => H_wM_m_l H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_wM_W_l H gP,
      fun _ _ => H_wM_L_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_H_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_m_l H,
      fun _ _ => H_Ml_w_l H gP,
      fun _ _ => H_Ml_W_l H,
      fun _ _ => H_Ml_L_l H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_H_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_l H,
      fun _ _ => H_lW_w_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_l H,
      fun _ _ => H_lW_M_l H,
      fun _ _ => H_Wm_H_l H bP,
      fun _ _ => H_Wm_l_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Wm_w_l H bP,
      fun h _ => absurd rfl h,
      fun _ _ => H_Wm_L_l H bP,
      fun _ _ => H_Wm_M_l H bP,
      fun _ _ => H_mL_H_l H vL,
      fun _ _ => H_mL_l_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_mL_w_l H,
      fun _ _ => H_mL_W_l H bP,
      fun _ h => absurd rfl h,
      fun _ _ => H_mL_M_l H vL,
      fun _ _ => H_Lw_H_l H,
      fun _ _ => H_Lw_l_l H,
      fun _ _ => H_Lw_m_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Lw_W_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Lw_M_l H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH = (s) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f6 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH = (s) * (-e2*k - e3*t + k*r + k) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f6 H) (f32 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH = (e3) * (t) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f11 H) (f9 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH = (-e1 - e3*t + q + 1) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f19 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tH = 1 by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact one_pos.le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tH = (p - s) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f28 H).le)]

/-- The outline `wlWmL`. -/
theorem outline_HwlWmL (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) (bP : 0 ≤ 1 - p - e3 * t) (gN : 1 - p - e3 * (1 - e2 * p) < 0) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![3, 1, 4, 2, 5] (by decide) _ _ aL (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wl_H_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_wl_m_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_wl_W_l H,
      fun _ _ => H_wl_L_l H,
      fun _ _ => H_wl_M_l H gN,
      fun _ _ => H_lW_H_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_l H,
      fun _ _ => H_lW_w_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_l H,
      fun _ _ => H_lW_M_l H,
      fun _ _ => H_Wm_H_l H bP,
      fun _ _ => H_Wm_l_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Wm_w_l H bP,
      fun h _ => absurd rfl h,
      fun _ _ => H_Wm_L_l H bP,
      fun _ _ => H_Wm_M_l H bP,
      fun _ _ => H_mL_H_l H vL,
      fun _ _ => H_mL_l_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_mL_w_l H,
      fun _ _ => H_mL_W_l H bP,
      fun _ h => absurd rfl h,
      fun _ _ => H_mL_M_l H vL,
      fun _ _ => H_Lw_H_l H,
      fun _ _ => H_Lw_l_l H,
      fun _ _ => H_Lw_m_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Lw_W_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Lw_M_l H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH = (k) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f3 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 2 tH = (e3) * (t) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f11 H) (f9 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 2 5 tH = (-e1 - e3*t + q + 1) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f19 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 2 5 3 tH = 1 by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact one_pos.le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tH = (p) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f5 H).le)]

/-- The outline `wMlWL`. -/
theorem outline_HwMlWL (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) (bN : 1 - p - e3 * t < 0) (gP : 0 ≤ 1 - p - e3 * (1 - e2 * p)) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![3, 6, 1, 4, 5] (by decide) _ _ aL (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wM_H_l H,
      fun _ _ => H_wM_l_l H gP,
      fun _ _ => H_wM_m_l H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_wM_W_l H gP,
      fun _ _ => H_wM_L_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_H_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Ml_m_l H,
      fun _ _ => H_Ml_w_l H gP,
      fun _ _ => H_Ml_W_l H,
      fun _ _ => H_Ml_L_l H gP,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_H_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_l H,
      fun _ _ => H_lW_w_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_l H,
      fun _ _ => H_lW_M_l H,
      fun _ _ => H_WL_H_l H vL,
      fun _ _ => H_WL_l_l H,
      fun _ _ => H_WL_m_l H bN,
      fun _ _ => H_WL_w_l H,
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => H_WL_M_l H vL,
      fun _ _ => H_Lw_H_l H,
      fun _ _ => H_Lw_l_l H,
      fun _ _ => H_Lw_m_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Lw_W_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Lw_M_l H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 6 1 tH = (s) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f6 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 6 1 4 tH = (s) * (-e2*k - e3*t + k*r + k) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (mul_pos (f6 H) (f32 H)).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tH = (-e1*k + e3*p*t + k*q + k) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f31 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 tH = (k + p) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f26 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 6 tH = (p - s) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f28 H).le)]

/-- The outline `wlWL`. -/
theorem outline_HwlWL (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r s t k e1 e2 e3 : ℝ} (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (vL : e3 * q ≤ 1 - p) (bN : 1 - p - e3 * t < 0) (gN : 1 - p - e3 * (1 - e2 * p) < 0) : 0 ≤ L.dot (zH p e3) tH
        := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 1) ![3, 1, 4, 5] (by decide) _ _ aL (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => H_wl_H_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_wl_m_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_wl_W_l H,
      fun _ _ => H_wl_L_l H,
      fun _ _ => H_wl_M_l H gN,
      fun _ _ => H_lW_H_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_lW_m_l H,
      fun _ _ => H_lW_w_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_lW_L_l H,
      fun _ _ => H_lW_M_l H,
      fun _ _ => H_WL_H_l H vL,
      fun _ _ => H_WL_l_l H,
      fun _ _ => H_WL_m_l H bN,
      fun _ _ => H_WL_w_l H,
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => H_WL_M_l H vL,
      fun _ _ => H_Lw_H_l H,
      fun _ _ => H_Lw_l_l H,
      fun _ _ => H_Lw_m_l H,
      fun _ h => absurd rfl h,
      fun _ _ => H_Lw_W_l H,
      fun h _ => absurd rfl h,
      fun _ _ => H_Lw_M_l H]
  · fin_cases i
    exacts [(show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 3 1 4 tH = (k) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f3 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 1 4 5 tH = (-e1*k + e3*p*t + k*q + k) by
            simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f31 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 4 5 3 tH = (k + p) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f26 H).le),
      (show 0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tH by
        rw [show orient (N p q r s k t) (dl p q r s k t e1 e2 e3) 5 3 1 tH = (p) by simp only [orient, N, dl, det3c, tH, Matrix.cons_val]; ring]
        exact (f5 H).le)]

/-! ### The two rows -/

/-- The ratios and the corners of a solid of the case. -/
theorem data (M : Model x L) (S : Shape L) : Par L.p L.q L.r L.s L.t L.k (1 - L.dlt) (1 - 1 / L.d2) (1 - 1 / L.d3) ∧
    Coords x L.p L.q L.r L.s L.t L.k (1 - L.dlt) (1 - 1 / L.d2) (1 - 1 / L.d3) := by
  have P := S.pos
  have T := S.ratios
  have d1 := P.d1
  have d2 := P.d2
  have d3 := P.d3
  have b21 := P.b21
  have b31 := P.b31
  have k0 : 0 < L.k := div_pos P.b32 P.b31
  have q0 : 0 < L.q := T.t0.trans T.tq
  have r0 : 0 < L.r := T.h0.trans T.hr
  have tT : L.t < L.k * L.r := by rw [← T.hk]; exact mul_lt_mul_of_pos_left T.hr k0
  have D1 : 1 < L.p + L.q := by
    have h : 0 < L.d1 * (L.p + L.q - 1) := by
      have e : L.d1 * (L.p + L.q - 1) = L.D1 - 1 := by unfold Letters.p Letters.q Letters.D1; field_simp; ring
      rw [e]; exact sub_pos.2 S.D1
    exact sub_pos.1 (pos_of_mul_pos_right h d1.le)
  have e11 : 1 - L.dlt < 1 := sub_lt_self _ (dlt_pos S)
  have e2 : ∀ d : ℝ, 1 ≤ d → 0 ≤ 1 - 1 / d ∧ 1 - 1 / d < 1 := fun d h =>
    ⟨sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le h)).2 h), sub_lt_self _ (one_div_pos.2 (zero_lt_one.trans_le h))⟩
  have e30 : 0 < 1 - 1 / L.d3 := sub_pos.2 ((div_lt_one d3).2 S.d3)
  refine ⟨⟨T.s0, T.sp, T.p1, T.t0, T.tq, T.q1, r0, T.r1, tT, k0, D1, sub_nonneg.2 (dlt_le S), e11, (e2 _ S.d2).1, (e2 _ S.d2).2, e30,
    (e2 _ S.d3.le).2⟩, ?_⟩
  have k1 := M.k1
  have k2 := M.k2
  have k3 := M.k3
  unfold IsCapWithNumbers at k1 k2 k3
  have n1 := d1.ne'
  have n2 := d2.ne'
  have n3 := d3.ne'
  have m2 := b21.ne'
  have m3 := b31.ne'
  have h4 : (1 + L.k - L.t * (1 - 1 / L.d3)) • (x 4 - x 0) = (x 1 - x 0) + L.k • (x 2 - x 0) + (-L.t) • (x 3 - x 0) := by
    have e : 1 + L.k - L.t * (1 - 1 / L.d3) = (1 + L.b31 + L.b32 - L.d3) / L.b31 := by
      unfold Letters.k Letters.t; field_simp; ring
    have c : L.b31 • ((x 1 - x 0) + L.k • (x 2 - x 0) + (-L.t) • (x 3 - x 0)) = (1 + L.b31 + L.b32 - L.d3) • (x 4 - x 0) := by
      have a : L.b31 * L.k = L.b32 := by unfold Letters.k; field_simp
      have b : L.b31 * L.t = L.d3 := by unfold Letters.t; field_simp
      rw [smul_add, smul_add, smul_smul, smul_smul, a, mul_neg, b]
      linear_combination (norm := module) k3
    rw [e, div_eq_inv_mul, mul_smul, ← c, inv_smul_smul₀ m3]
  have h5 : (L.p + L.q - (1 - L.dlt)) • (x 5 - x 0) = (-1 : ℝ) • (x 1 - x 0) + L.p • (x 2 - x 0) + L.q • (x 3 - x 0) := by
    have e : L.p + L.q - (1 - L.dlt) = (1 + L.b12 + L.b13 - L.d1) / L.d1 := by
      unfold Letters.p Letters.q Letters.dlt; field_simp; ring
    have c : L.d1 • ((-1 : ℝ) • (x 1 - x 0) + L.p • (x 2 - x 0) + L.q • (x 3 - x 0)) = (1 + L.b12 + L.b13 - L.d1) • (x 5 - x 0) := by
      have a : L.d1 * L.p = L.b12 := by unfold Letters.p; field_simp
      have b : L.d1 * L.q = L.b13 := by unfold Letters.q; field_simp
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, a, b]
      linear_combination (norm := module) k1
    rw [e, div_eq_inv_mul, mul_smul, ← c, inv_smul_smul₀ n1]
  have h6 : (1 - L.s * (1 - 1 / L.d2) + L.s * L.r) • (x 6 - x 0) =
      (x 1 - x 0) + (-L.s) • (x 2 - x 0) + (L.s * L.r) • (x 3 - x 0) := by
    have e : 1 - L.s * (1 - 1 / L.d2) + L.s * L.r = (1 + L.b21 + L.b23 - L.d2) / L.b21 := by
      unfold Letters.s Letters.r; field_simp; ring
    have c : L.b21 • ((x 1 - x 0) + (-L.s) • (x 2 - x 0) + (L.s * L.r) • (x 3 - x 0)) = (1 + L.b21 + L.b23 - L.d2) • (x 6 - x 0) := by
      have a : L.b21 * L.s = L.d2 := by unfold Letters.s; field_simp
      have b : L.b21 * (L.s * L.r) = L.b23 := by unfold Letters.s Letters.r; field_simp
      rw [smul_add, smul_add, smul_smul, smul_smul, mul_neg, a, b]
      linear_combination (norm := module) k2
    rw [e, div_eq_inv_mul, mul_smul, ← c, inv_smul_smul₀ m2]
  intro i
  fin_cases i
  · simp [dl, N, vec]
  · simp [dl, N, vec]
  · simp [dl, N, vec]
  · simp [dl, N, vec]
  · simpa [dl, N, vec] using h4
  · simpa [dl, N, vec] using h5
  · simpa [dl, N, vec] using h6

/-- **The first row**, `l · ((1 - r) l - e₁ m + r e₁ w) ≥ 0`, where `e₁ = 1 - 1 / d₁`. -/
theorem first_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ L.dot (1, 0, 0) (1 - L.r, -(1 - L.dlt), L.r * (1 - L.dlt)) := by
  obtain ⟨H, D⟩ := data M S
  have flip : ∀ a b : ℝ × ℝ × ℝ, L.dot a b = L.dot b a := fun a b => by simp only [Letters.dot]; ring
  rw [flip]
  change 0 ≤ L.dot (zJ L.r (1 - L.dlt)) tJ
  rcases le_or_gt (1 - L.dlt) (L.s * (1 - L.r)) with h | he
  · have C := capRows M S hN
    have C0 : 0 ≤ L.dot L.uM (1, 0, 0) := by
      have e : L.dot L.uM (1, 0, 0) = L.dot L.uM (1, -(1 - L.q), -L.q) + (1 - L.q) * L.dot L.uM (0, 1, 0) + L.q * L.dot L.uM vw := by
        simp only [Letters.dot, vw]; ring
      linarith [C.high, mul_nonneg (sub_nonneg.2 H.q1.le) C.Mm, mul_pos (H.t0.trans H.tq) C.Mw]
    have g0 : 0 ≤ L.dot (1, 0, 0) (1, 0, 0) := by
      have k := M.gram 1 0 0 (by norm_num)
      simp only [Letters.dot]; linarith
    have e : L.s * L.dot (zJ L.r (1 - L.dlt)) tJ =
        (1 - L.dlt) * L.dot L.uM (1, 0, 0) + (L.s * (1 - L.r) - (1 - L.dlt)) * L.dot (1, 0, 0) (1, 0, 0) := by
      simp only [Letters.dot, zJ, tJ, Letters.uM]; ring
    refine nonneg_of_mul_nonneg_right ?_ H.s0
    rw [e]
    exact add_nonneg (mul_nonneg H.e10 C0) (mul_nonneg (sub_nonneg.2 h) g0)
  rcases le_or_gt 0 (1 - L.r - (1 - L.dlt) + (1 - L.dlt) * (1 - 1 / L.d3) * L.r) with aP | aN <;>
    rcases le_or_gt 0 (L.p * (1 - L.r) - (1 - L.dlt)) with wP | wN
  · exact outline_JHlWmLw M hN H D he aP wP
  · exact outline_JHlWmL M hN H D he aP wN
  · exact outline_JHlmLw M hN H D he aN wP
  · exact outline_JHlmL M hN H D he aN wN

/-- **The second row**, `w · (-e₃ l + p e₃ m + (1 - p) w) ≥ 0`, where `e₃ = 1 - 1 / d₃`. -/
theorem second_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ L.dot (0, 0, 1) (-(1 - 1 / L.d3), L.p * (1 - 1 / L.d3), 1 - L.p) := by
  obtain ⟨H, D⟩ := data M S
  have flip : ∀ a b : ℝ × ℝ × ℝ, L.dot a b = L.dot b a := fun a b => by simp only [Letters.dot]; ring
  rw [flip]
  change 0 ≤ L.dot (zH L.p (1 - 1 / L.d3)) tH
  rcases le_or_gt ((1 - 1 / L.d3) * L.q) (1 - L.p) with vL | vH <;>
    rcases le_or_gt 0 (1 - L.p - (1 - 1 / L.d3) * L.t) with bP | bN <;>
    rcases le_or_gt 0 (1 - L.p - (1 - 1 / L.d3) * (1 - (1 - 1 / L.d2) * L.p)) with gP | gN
  · exact outline_HwMlWmL M hN H D vL bP gP
  · exact outline_HwlWmL M hN H D vL bP gN
  · exact outline_HwMlWL M hN H D vL bN gP
  · exact outline_HwlWL M hN H D vL bN gN
  · exact outline_HwMlWmH M hN H D vH bP gP
  · exact outline_HwlWmH M hN H D vH bP gN
  · exact outline_HwMlWH M hN H D vH bN gP
  · exact outline_HwlWH M hN H D vH bN gN

end MinimalityExtra.TricappedTwoOutlineRows
