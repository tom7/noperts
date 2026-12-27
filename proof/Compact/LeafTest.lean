module

public import Compact.Contacts
public import Compact.Corners

@[expose] public section

/-!
# What a successful test says, as integer inequalities for each corner

`leafA_spec`, `leafB_spec`: if the test of a leaf succeeds, there are contacts and multipliers such that finitely many integer inequalities hold (`LeafOK`). Here nothing is packed any more.
-/

set_option linter.concreteInstances false -- `[Lane]` is a parameter without a type

namespace Compact.Kernel

set_option exponentiation.threshold 100000

open scoped Matrix

/-! ### The corners -/

/-- The corner views. -/
def nu (pv qv : ℕ → ℤ) (i v : ℕ) : ℤ := match i with | 0 => 16384 | 1 => pv v | _ => qv v

/-- Coordinate `i` of `n × c_s` for the corner view `v`. -/
def dd (ν γ : ℕ → ℕ → ℤ) (i s v : ℕ) : ℤ :=
  match i with
  | 0 => ν 1 v * γ 2 s - ν 2 v * γ 1 s
  | 1 => ν 2 v * γ 0 s - ν 0 v * γ 2 s
  | _ => ν 0 v * γ 1 s - ν 1 v * γ 0 s

/-- The matrix `∑ d_s x_sᵀ`. -/
def ww (ν γ : ℕ → ℕ → ℤ) (x : ℕ → Pt) (i l v : ℕ) : ℤ := ∑ s ∈ Finset.range 8, dd ν γ i s v * coord l (x s)

/-- What the multipliers sum up to: the vector `a` for the rotations, the quaternion `m` for the others, and the sums `av`, `mv` of the absolute values. -/
structure Mul where
  (a0 a1 a2 av m0 m1 m2 m3 mv : ℤ)

/-- No multipliers. -/
def Mul.none : Mul := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- All sums are at most `B`. -/
structure Mul.Le (μ : Mul) (B : ℤ) : Prop where
  a0 : |μ.a0| ≤ B
  a1 : |μ.a1| ≤ B
  a2 : |μ.a2| ≤ B
  av : |μ.av| ≤ B
  m0 : |μ.m0| ≤ B
  m1 : |μ.m1| ≤ B
  m2 : |μ.m2| ≤ B
  m3 : |μ.m3| ≤ B
  mv : |μ.mv| ≤ B

/-- The combination of the inequalities of the cell holds. -/
structure Mul.Holds (μ : Mul) (d : ℕ) (n : Fin 3 → ℝ) (t : ℝ) (u : Fin 3 → ℝ) : Prop where
  av : 0 ≤ μ.av
  mv : 0 ≤ μ.mv
  turn : μ.a0 * u 0 + μ.a1 * u 1 + μ.a2 * u 2 ≤ μ.av * |t|
  flip : ∀ Y : ℝ, 0 ≤ Y → Y ^ 2 = d * (n ⬝ᵥ n) →
    t * (n ⬝ᵥ ![(μ.m1 : ℝ), μ.m2, μ.m3]) + u ⬝ᵥ ((μ.m0 : ℝ) • n + ![(μ.m1 : ℝ), μ.m2, μ.m3] ⨯₃ n) ≤ μ.mv * (|t| * Y)

/-- The contribution of the multipliers; `at'` stands for `|t|`. -/
def Mz (d : ℕ) (μ : Mul) (al : ℕ) (ν : ℕ → ℕ → ℤ) (t u0 u1 u2 at' : ℤ) (v : ℕ) : ℤ :=
  536870912 * (t * (μ.m1 * ν 0 v + (μ.m2 * ν 1 v + μ.m3 * ν 2 v)) +
    (u0 * ((μ.a0 + μ.m0) * ν 0 v + (μ.m2 * ν 2 v + -(μ.m3 * ν 1 v))) + (u1 * ((μ.a1 + μ.m3) * ν 0 v + (μ.m0 * ν 1 v + -(μ.m1 * ν 2 v))) +
      u2 * ((μ.a2 + -μ.m2) * ν 0 v + (μ.m1 * ν 1 v + μ.m0 * ν 2 v))))) +
  -at' * ((8796093022208 * μ.av + 268435456 * μ.mv * (268435456 / al + 1 : ℕ)) + μ.mv * al * (d * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)))

/-- The integer inequalities of a leaf for the vertices `l`: `μ` are the multipliers, `γ` the contacts, `x` their vertices, and `m` bounds the outer supports. -/
def ListOK (d : ℕ) (l : List Pt) (unit : ℕ) (μ : Mul) (al : ℕ) (γ : ℕ → ℕ → ℤ) (x : ℕ → Pt) (c : ℕ) (pv qv : ℕ → ℤ) (b : Box) : Prop :=
  ∃ m : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, ∀ y ∈ l,
      dd (nu pv qv) γ 0 s v * coord 0 y + dd (nu pv qv) γ 1 s v * coord 1 y + dd (nu pv qv) γ 2 s v * coord 2 y ≤ m s v) ∧
    (∀ v < 4, (c ≠ 1 → ww (nu pv qv) γ x 0 0 v - ww (nu pv qv) γ x 1 1 v - ww (nu pv qv) γ x 2 2 v - ∑ s ∈ Finset.range 8, m s v - 1 ≤ 0) ∧
      (c ≠ 2 → ww (nu pv qv) γ x 1 1 v - ww (nu pv qv) γ x 0 0 v - ww (nu pv qv) γ x 2 2 v - ∑ s ∈ Finset.range 8, m s v - 1 ≤ 0) ∧
      (c ≠ 3 → ww (nu pv qv) γ x 2 2 v - ww (nu pv qv) γ x 0 0 v - ww (nu pv qv) γ x 1 1 v - ∑ s ∈ Finset.range 8, m s v - 1 ≤ 0)) ∧
    ∀ r < 8, ∀ v < 4,
      0 ≤ unit * Mz d μ al (nu pv qv) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) |tC c b r| v +
        32768 * Fz (ww (nu pv qv) γ x) (fun v => ∑ s ∈ Finset.range 8, m s v) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) v

/-- The inequalities hold for all lists of the vertices, with the same multipliers, contacts and numbers `idx` of their vertices. -/
def LeafOK (P : Solid) (d : ℕ) (W : List Wall) (c : ℕ) (pv qv : ℕ → ℤ) (b : Box) : Prop :=
  ∃ (μ : Mul) (al : ℕ), 4096 ≤ al ∧ (∀ n t u, Cell d W n t u → μ.Holds d n t u) ∧ ∃ (γ : ℕ → ℕ → ℤ) (idx : ℕ → ℕ), (∀ i, ∑ s ∈ Finset.range 8, γ i s = 0) ∧
    ∀ l ∈ P.lists, ListOK d l P.unit μ al γ (fun s => pick l (idx s)) c pv qv b

/-- The four corner views hull all views of the box; with `sym`, those with `q ≤ p`. -/
structure Hull (sym : Bool) (b : Box) (pv qv : ℕ → ℤ) : Prop where
  bp : ∀ v < 4, |pv v| ≤ 16384
  bq : ∀ v < 4, |qv v| ≤ 16384
  hull : ∀ x y : ℝ, (b.p0 : ℝ) - 16384 ≤ x → x ≤ (b.p1 : ℝ) - 16384 → (b.q0 : ℝ) - 16384 ≤ y → y ≤ (b.q1 : ℝ) - 16384 → (sym = true → y ≤ x) →
    ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v ∈ Finset.range 4, w v = 1 ∧ ∑ v ∈ Finset.range 4, w v * pv v = x ∧ ∑ v ∈ Finset.range 4, w v * qv v = y

/-- Four values. -/
def f4 (x0 x1 x2 x3 : ℤ) (v : ℕ) : ℤ := match v with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

theorem f4_forall {x0 x1 x2 x3 : ℤ} {Q : ℤ → Prop} (h0 : Q x0) (h1 : Q x1) (h2 : Q x2) (h3 : Q x3) : ∀ v < 4, Q (f4 x0 x1 x2 x3 v) := by
  intro v hv; interval_cases v <;> assumption

theorem hull4 {sym : Bool} {b : Box} {P0 P1 P2 P3 Q0 Q1 Q2 Q3 : ℤ} (a0 : |P0| ≤ 16384) (a1 : |P1| ≤ 16384) (a2 : |P2| ≤ 16384) (a3 : |P3| ≤ 16384)
    (b0 : |Q0| ≤ 16384) (b1 : |Q1| ≤ 16384) (b2 : |Q2| ≤ 16384) (b3 : |Q3| ≤ 16384)
    (h : ∀ x y : ℝ, (b.p0 : ℝ) - 16384 ≤ x → x ≤ (b.p1 : ℝ) - 16384 → (b.q0 : ℝ) - 16384 ≤ y → y ≤ (b.q1 : ℝ) - 16384 → (sym = true → y ≤ x) →
      ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ (1 - α) * (1 - β) * P0 + α * (1 - β) * P1 + (1 - α) * β * P2 + α * β * P3 = x ∧
        (1 - α) * (1 - β) * Q0 + α * (1 - β) * Q1 + (1 - α) * β * Q2 + α * β * Q3 = y) :
    Hull sym b (f4 P0 P1 P2 P3) (f4 Q0 Q1 Q2 Q3) := by
  refine ⟨f4_forall (Q := fun x => |x| ≤ 16384) a0 a1 a2 a3, f4_forall (Q := fun x => |x| ≤ 16384) b0 b1 b2 b3, fun x y h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨α, β, hα, hα', hβ, hβ', hx, hy⟩ := h x y h1 h2 h3 h4 h5
  have : 0 ≤ 1 - α := by linarith
  have : 0 ≤ 1 - β := by linarith
  refine ⟨fun v => match v with | 0 => (1 - α) * (1 - β) | 1 => α * (1 - β) | 2 => (1 - α) * β | _ => α * β, fun v => ?_, ?_, ?_, ?_⟩
  · dsimp only; split <;> positivity
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; rw [← hx]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; rw [← hy]; ring

theorem nu_bd {sym : Bool} {b : Box} {pv qv : ℕ → ℤ} (h : Hull sym b pv qv) (i : ℕ) : ∀ v < 4, |nu pv qv i v| ≤ 16384 := by
  intro v hv; unfold nu; split
  · norm_num
  · exact h.bp v hv
  · exact h.bq v hv

/-! ### The multipliers -/

theorem Mz_bd {d : ℕ} (hd : d ≤ 2) {μ : Mul} (hμ : μ.Le (2 ^ 26)) {al : ℕ} (hal : 4096 ≤ al) (hal' : al < 2 ^ 15) {ν : ℕ → ℕ → ℤ} {t u0 u1 u2 : ℤ} {v : ℕ} (hν : ∀ i, |ν i v| ≤ 16384)
    (bt : |t| ≤ 16384) (b0 : |u0| ≤ 16384) (b1 : |u1| ≤ 16384) (b2 : |u2| ≤ 16384) : |Mz d μ al ν t u0 u1 u2 |t| v| ≤ 2 ^ 90 := by
  have ad : ∀ {x y A B : ℤ}, |x| ≤ A → |y| ≤ B → |x + y| ≤ A + B := fun h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  have ne : ∀ {x A : ℤ}, |x| ≤ A → |-x| ≤ A := fun h => (abs_neg _).trans_le h
  have m1 : ∀ {x i}, |x| ≤ 2 ^ 26 → |x * ν i v| ≤ 2 ^ 40 := fun h => (abs_mul_le h (hν _)).trans (by norm_num)
  have m2 : ∀ {x y i}, |x| ≤ 2 ^ 26 → |y| ≤ 2 ^ 26 → |(x + y) * ν i v| ≤ 2 ^ 41 := fun h h' => (abs_mul_le (ad h h') (hν _)).trans (by norm_num)
  have a0 := abs_mul_le bt (ad (m1 (i := 0) hμ.m1) (ad (m1 (i := 1) hμ.m2) (m1 (i := 2) hμ.m3)))
  have a1 := abs_mul_le b0 (ad (m2 (i := 0) hμ.a0 hμ.m0) (ad (m1 (i := 2) hμ.m2) (ne (m1 (i := 1) hμ.m3))))
  have a2 := abs_mul_le b1 (ad (m2 (i := 0) hμ.a1 hμ.m3) (ad (m1 (i := 1) hμ.m0) (ne (m1 (i := 2) hμ.m1))))
  have a3 := abs_mul_le b2 (ad (m2 (i := 0) hμ.a2 (ne hμ.m2)) (ad (m1 (i := 1) hμ.m1) (m1 (i := 2) hμ.m0)))
  have hdiv : |((268435456 / al + 1 : ℕ) : ℤ)| ≤ 2 ^ 17 := by
    have : 268435456 / al ≤ 268435456 / 4096 := Nat.div_le_div_left hal (by norm_num)
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 268435456 / al + 1 ≤ 2 ^ 17)
  have ha : |(al : ℤ)| ≤ 2 ^ 15 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hal'.le
  have sq : ∀ i, |ν i v ^ 2| ≤ 16384 * 16384 := fun i => by rw [pow_two]; exact abs_mul_le (hν i) (hν i)
  have num : ∀ k : ℕ, |(k : ℤ)| ≤ k := fun k => (Nat.abs_cast k).le
  have k0 := ad (ad (abs_mul_le (num 8796093022208) hμ.av) (abs_mul_le (abs_mul_le (num 268435456) hμ.mv) hdiv))
    (abs_mul_le (abs_mul_le hμ.mv ha) (abs_mul_le ((num d).trans (Nat.cast_le.mpr hd)) (ad (ad (sq 0) (sq 1)) (sq 2))))
  have at' : |(-|t|)| ≤ 16384 := by rw [abs_neg, abs_abs]; exact bt
  exact (ad (abs_mul_le (num 536870912) (ad a0 (ad a1 (ad a2 a3)))) (abs_mul_le at' k0)).trans (by norm_num)

/-- Add the inequality `w` with the multiplier `v`. -/
def Mul.add (μ : Mul) (v : ℤ) (w : Wall) : Mul :=
  match w with
  | .turn a k => { μ with a0 := μ.a0 + v * a.1, a1 := μ.a1 + v * a.2.1, a2 := μ.a2 + v * a.2.2, av := μ.av + |v| * k }
  | .flip m₀ m k => { μ with m0 := μ.m0 + v * m₀, m1 := μ.m1 + v * m.1, m2 := μ.m2 + v * m.2.1, m3 := μ.m3 + v * m.2.2, mv := μ.mv + |v| * k }

theorem Mul.Holds.add {d : ℕ} {μ : Mul} {n : Fin 3 → ℝ} {t : ℝ} {u : Fin 3 → ℝ} (h : μ.Holds d n t u) (v : ℤ) {w : Wall} (hw : w.Holds d n t u) : (μ.add v w).Holds d n t u := by
  have p : ∀ {x X : ℝ}, |x| ≤ X → v * x ≤ |(v : ℝ)| * X := fun {x X} h => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  cases w with
  | turn a k =>
    refine { h with av := add_nonneg h.av (mul_nonneg (abs_nonneg v) (Nat.cast_nonneg k)), turn := ?_ }
    have := p hw
    simp only [vec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at this
    simp only [Mul.add]; push_cast
    linarith [h.turn]
  | flip m₀ m k =>
    refine { h with mv := add_nonneg h.mv (mul_nonneg (abs_nonneg v) (Nat.cast_nonneg k)), flip := fun Y hY hY2 => ?_ }
    have := p (abs_le_of_sq_le_sq (hw.trans_eq (by rw [mul_pow, mul_pow, sq_abs, hY2]; ring)) (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (abs_nonneg t) hY)))
    have h2 := h.flip Y hY hY2
    simp only [vec, dotProduct, Fin.sum_univ_three, Matrix.cons_val, crossProduct, LinearMap.mk₂_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this h2 ⊢
    simp only [Mul.add]; push_cast
    linarith

theorem Mul.Le.add {μ : Mul} {B X v : ℤ} (h : μ.Le B) (hv : |v| ≤ X) {w : Wall} (hw : w.Small) : (μ.add v w).Le (B + 128 * X) := by
  have hX : 0 ≤ X := (abs_nonneg v).trans hv
  have ad : ∀ {x y : ℤ}, |x| ≤ B → y.natAbs ≤ 128 → |x + v * y| ≤ B + 128 * X := fun {x y} h1 h2 =>
    (abs_add_le _ _).trans (add_le_add h1 ((abs_mul_le hv (by rw [Int.abs_eq_natAbs]; exact_mod_cast h2 : |y| ≤ 128)).trans_eq (mul_comm _ _)))
  have le : ∀ {x : ℤ}, |x| ≤ B → |x| ≤ B + 128 * X := fun h => by linarith
  have aa : ∀ {x : ℤ} {k : ℕ}, |x| ≤ B → k ≤ 128 → |x + |v| * k| ≤ B + 128 * X := fun {x k} h hk => by
    have := mul_le_mul hv (show (k : ℤ) ≤ 128 by exact_mod_cast hk) (Nat.cast_nonneg k) hX
    exact (abs_add_le _ _).trans (add_le_add h (by rw [abs_mul, abs_abs, Nat.abs_cast]; linarith))
  cases w with
  | turn a k => exact ⟨ad h.a0 hw.1, ad h.a1 hw.2.1, ad h.a2 hw.2.2.1, aa h.av hw.2.2.2, le h.m0, le h.m1, le h.m2, le h.m3, le h.mv⟩
  | flip m₀ m k => exact ⟨le h.a0, le h.a1, le h.a2, le h.av, ad h.m0 hw.1, ad h.m1 hw.2.1, ad h.m2 hw.2.2.1, ad h.m3 hw.2.2.2.1, aa h.mv hw.2.2.2.2⟩

theorem Mul.none_le : Mul.none.Le 0 := by constructor <;> simp [Mul.none]
theorem Mul.none_holds (d : ℕ) (n : Fin 3 → ℝ) (t : ℝ) (u : Fin 3 → ℝ) : Mul.none.Holds d n t u := by
  refine ⟨le_rfl, le_rfl, by simp [Mul.none], fun Y _ _ => ?_⟩
  simp [Mul.none, dotProduct, Fin.sum_univ_three, crossProduct]

theorem fld_lt (D b i : ℕ) : fld D b i < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)

theorem slope_le (d : ℕ) {i : ℕ} (h : i < 16) : 4096 ≤ slope d i ∧ slope d i < 2 ^ 15 := by
  unfold slope
  split <;> simp only [natAdd, natMul] <;> omega

/-! ### The corner views, packed -/

section
variable [Lane]

theorem P4_f4 (x0 x1 x2 x3 : ℤ) : P4 (f4 x0 x1 x2 x3) = x0 + Bz (ZMod M1) * x1 + Bz (ZMod M1) ^ 2 * x2 + Bz (ZMod M1) ^ 3 * x3 := by
  unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; ring

theorem E4_cast : ((E4 : ℕ) : ZMod M1) = 16384 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
  unfold E4; rw [Nat.cast_mul, den_cast, one4_cast]

theorem pack_cast (x0 x1 c0 c1 : ℕ) : ((pack x0 x1 c0 c1 : ℕ) : ZMod M1) =
    -(16384 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3)) + (x0 * c0 + x1 * c1) := by
  show ((nE4 + (x0 * c0 + x1 * c1) : ℕ) : ZMod M1) = _
  unfold nE4; push_cast; rw [N1_cast, E4_cast]; ring

theorem packsq_cast (x0 x1 c0 c1 : ℕ) : ((packsq x0 x1 c0 c1 : ℕ) : ZMod M1) = ((x0 : ZMod M1) - 16384) ^ 2 * c0 + ((x1 : ZMod M1) - 16384) ^ 2 * c1 := by
  have h : ∀ x : ℕ, ((dist x den : ℕ) : ZMod M1) * ((dist x den : ℕ) : ZMod M1) = ((x : ZMod M1) - 16384) ^ 2 := by
    intro x
    rw [← Int.cast_natCast (R := ZMod M1), dist_cast, ← Int.cast_mul, abs_mul_abs_self]; unfold den; push_cast; ring
  show ((dist x0 den * dist x0 den * c0 + dist x1 den * dist x1 den * c1 : ℕ) : ZMod M1) = _
  push_cast; rw [h, h]

theorem views_spec {sym : Bool} {b : Box} (o : b.Ordered) {k : ℕ → ℕ → ℕ → Bool} (h : views sym b.p0 b.p1 b.q0 b.q1 k = true) :
    ∃ pv qv P Q R, k P Q R = true ∧ Hull sym b pv qv ∧ (P : ZMod M1) = P4 pv ∧ (Q : ZMod M1) = P4 qv ∧
      (R : ZMod M1) = P4 fun v => pv v ^ 2 + qv v ^ 2 := by
  have bd : ∀ {x : ℕ}, x ≤ 32768 → |(x : ℤ) - 16384| ≤ 16384 := fun h => by rw [abs_le]; constructor <;> omega
  have bp0 := bd (o.p.trans o.p1); have bp1 := bd o.p1; have bq0 := bd (o.q.trans o.q1); have bq1 := bd o.q1
  have sq4 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ℤ, (P4 fun v => f4 x0 x1 x2 x3 v ^ 2 + f4 y0 y1 y2 y3 v ^ 2) =
      ((x0 : ZMod M1) ^ 2 + (y0 : ZMod M1) ^ 2) + Bz (ZMod M1) * ((x1 : ZMod M1) ^ 2 + (y1 : ZMod M1) ^ 2) + Bz (ZMod M1) ^ 2 * ((x2 : ZMod M1) ^ 2 + (y2 : ZMod M1) ^ 2) +
        Bz (ZMod M1) ^ 3 * ((x3 : ZMod M1) ^ 2 + (y3 : ZMod M1) ^ 2) := by
    intros; unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; push_cast; ring
  unfold views at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    refine ⟨f4 (b.q0 - 16384) (b.p1 - 16384) (b.q1 - 16384) (b.p1 - 16384), f4 (b.q0 - 16384) (b.q0 - 16384) (b.q1 - 16384) (b.q1 - 16384), _, _, _, h,
      hull4 bq0 bp1 bq1 bp1 bq0 bq0 bq1 bq1 fun x y h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_⟩
    · obtain ⟨β, hβ, hβ', e⟩ := exists_lerp h3 h4
      obtain ⟨α, hα, hα', e'⟩ := exists_lerp (h5 hc.1) h2
      refine ⟨α, β, hα, hα', hβ, hβ', ?_, ?_⟩ <;> push_cast
      · rw [e', e]; ring
      · rw [e]; ring
    · rw [P4_f4, natAdd, natMul, Nat.cast_add, Nat.cast_mul, pack_cast]; unfold p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
    · rw [P4_f4, pack_cast]; unfold q1c q0c; push_cast; rw [X1_cast, X2_cast]; ring
    · rw [sq4, natAdd, natAdd, Nat.cast_add, Nat.cast_add, packsq_cast, packsq_cast, packsq_cast]
      unfold q1c q0c p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
  · split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      refine ⟨f4 (b.p0 - 16384) (b.p1 - 16384) (b.p0 - 16384) (b.p1 - 16384), f4 (b.q0 - 16384) (b.q0 - 16384) (b.p0 - 16384) (b.p1 - 16384), _, _, _, h,
        hull4 bp0 bp1 bp0 bp1 bq0 bq0 bp0 bp1 fun x y h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_⟩
      · obtain ⟨α, hα, hα', e⟩ := exists_lerp h1 h2
        obtain ⟨β, hβ, hβ', e'⟩ := exists_lerp h3 (h5 hc.1)
        refine ⟨α, β, hα, hα', hβ, hβ', ?_, ?_⟩ <;> push_cast
        · rw [e]; ring
        · rw [e', e]; ring
      · rw [P4_f4, pack_cast]; unfold p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
      · rw [P4_f4, natAdd, natMul, Nat.cast_add, Nat.cast_mul, pack_cast]; unfold q0c; push_cast; rw [X1_cast, X2_cast, X3_cast]; ring
      · rw [sq4, natAdd, natAdd, Nat.cast_add, Nat.cast_add, packsq_cast, packsq_cast, packsq_cast]
        unfold q0c p1c p0c; push_cast; rw [X1_cast, X2_cast, X3_cast]; ring
    · refine ⟨f4 (b.p0 - 16384) (b.p1 - 16384) (b.p0 - 16384) (b.p1 - 16384), f4 (b.q0 - 16384) (b.q0 - 16384) (b.q1 - 16384) (b.q1 - 16384), _, _, _, h,
        hull4 bp0 bp1 bp0 bp1 bq0 bq0 bq1 bq1 fun x y h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_⟩
      · obtain ⟨α, hα, hα', e⟩ := exists_lerp h1 h2
        obtain ⟨β, hβ, hβ', e'⟩ := exists_lerp h3 h4
        refine ⟨α, β, hα, hα', hβ, hβ', ?_, ?_⟩ <;> push_cast
        · rw [e]; ring
        · rw [e']; ring
      · rw [P4_f4, pack_cast]; unfold p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
      · rw [P4_f4, pack_cast]; unfold q1c q0c; push_cast; rw [X1_cast, X2_cast]; ring
      · rw [sq4, natAdd, Nat.cast_add, packsq_cast, packsq_cast]
        unfold q1c q0c p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring

theorem E4_P4 : ((E4 : ℕ) : ZMod M1) = P4 fun _ => 16384 := by
  rw [E4_cast]; unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-! ### The multipliers, packed -/

theorem zn_cast (x : ℤ) : ((zn x : ℕ) : ZMod M1) = (x : ZMod M1) := by
  cases x with
  | ofNat n => simp [zn]
  | negSucc n =>
    show ((N1 * (n + 1) : ℕ) : ZMod M1) = _
    rw [Nat.cast_mul, N1_cast, Int.cast_negSucc]; push_cast; ring

/-- The numbers of the checker stand for the integers. -/
structure Sums.Is (s : Sums) (μ : Mul) : Prop where
  a0 : (s.a0 : ZMod M1) = (μ.a0 : ZMod M1)
  a1 : (s.a1 : ZMod M1) = (μ.a1 : ZMod M1)
  a2 : (s.a2 : ZMod M1) = (μ.a2 : ZMod M1)
  av : (s.av : ℤ) = μ.av
  m0 : (s.m0 : ZMod M1) = (μ.m0 : ZMod M1)
  m1 : (s.m1 : ZMod M1) = (μ.m1 : ZMod M1)
  m2 : (s.m2 : ZMod M1) = (μ.m2 : ZMod M1)
  m3 : (s.m3 : ZMod M1) = (μ.m3 : ZMod M1)
  mv : (s.mv : ℤ) = μ.mv

theorem ext_spec {d n1 n2 nq T U0 U1 U2 AT : ℕ} {s : Sums} {μ : Mul} {al : ℕ} {ν : ℕ → ℕ → ℤ} {t u0 u1 u2 a : ℕ → ℤ} (hs : s.Is μ) (h0 : ν 0 = fun _ => 16384)
    (h1 : (n1 : ZMod M1) = P4 (ν 1)) (h2 : (n2 : ZMod M1) = P4 (ν 2)) (hnn : (nq : ZMod M1) = P4 fun v => d * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2))
    (hT : (T : ZMod M1) = P8 t) (hU0 : (U0 : ZMod M1) = P8 u0) (hU1 : (U1 : ZMod M1) = P8 u1) (hU2 : (U2 : ZMod M1) = P8 u2) (hA : (AT : ZMod M1) = P8 a) :
    ((ext n1 n2 nq s al T U0 U1 U2 AT : ℕ) : ZMod M1) = P32 fun r v => Mz d μ al ν (t r) (u0 r) (u1 r) (u2 r) (a r) v := by
  have hE : ((E4 : ℕ) : ZMod M1) = P4 (ν 0) := by rw [h0]; exact E4_P4
  have e1 : ∀ {m n : ℕ} {z : ℤ} {g : ℕ → ℤ}, (m : ZMod M1) = (z : ZMod M1) → (n : ZMod M1) = P4 g → ((Nat.mul m n : ℕ) : ZMod M1) = P4 fun v => z * g v := fun a b => by
    rw [natMul, Nat.cast_mul, a, b, P4_smul]
  have ad : ∀ {m n : ℕ} {y z : ℤ}, (m : ZMod M1) = (y : ZMod M1) → (n : ZMod M1) = (z : ZMod M1) → ((Nat.add m n : ℕ) : ZMod M1) = ((y + z : ℤ) : ZMod M1) := fun a b => by
    rw [natAdd, Nat.cast_add, a, b, Int.cast_add]
  have su : ((sb s.a2 s.m2 : ℕ) : ZMod M1) = ((μ.a2 + -μ.m2 : ℤ) : ZMod M1) := by rw [sb_cast, hs.a2, hs.m2]; push_cast; ring
  have e2 : ((Nat.add (Nat.mul (Nat.add (Nat.mul 8796093022208 s.av) (Nat.mul (Nat.mul denSq s.mv) (Nat.add (Nat.div denSq al) 1))) one4) (Nat.mul (Nat.mul s.mv al) nq) : ℕ) : ZMod M1) =
      P4 fun v => (8796093022208 * μ.av + 268435456 * μ.mv * (268435456 / al + 1 : ℕ)) + μ.mv * al * (d * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)) := by
    rw [← hs.av, ← hs.mv]
    show (((8796093022208 * s.av + 268435456 * s.mv * (268435456 / al + 1)) * one4 + s.mv * al * nq : ℕ) : ZMod M1) = _
    generalize 268435456 / al + 1 = be
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (s.mv * al), hnn, one4_cast]
    unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have e3 : ((Nat.mul N1 AT : ℕ) : ZMod M1) = P8 fun r => -a r := by
    rw [natMul, Nat.cast_mul, N1_cast, hA]; have := P8_smul (-1) a; push_cast at this; rw [this]; congr 1; funext r; ring
  have k := fun f => P32_smul 536870912 f
  push_cast at k
  unfold ext
  rw [natAdd (Nat.mul 536870912 _), natMul 536870912, natMul (Nat.mul N1 AT), Nat.cast_add, Nat.cast_mul (Nat.mul N1 AT), e2, e3, Nat.cast_mul]
  simp only [natMul T, natMul U0, natMul U1, natMul U2, Nat.cast_mul, natAdd (Nat.mul _ E4), natAdd (Nat.mul _ n1), natAdd (T * _), natAdd (U0 * _), natAdd (U1 * _),
    Nat.cast_add, sb_cast (Nat.mul _ _), e1 hs.m1 hE, e1 hs.m2 h1, e1 hs.m3 h2, e1 (ad hs.a0 hs.m0) hE, e1 hs.m2 h2, e1 hs.m3 h1, e1 (ad hs.a1 hs.m3) hE, e1 hs.m0 h1, e1 hs.m1 h2, e1 su hE,
    e1 hs.m1 h1, e1 hs.m0 h2, hT, hU0, hU1, hU2, P4_neg, P4_add, P8_mul, P32_add, Nat.cast_ofNat, k]
  rfl

theorem Sums.Is.add {s : Sums} {μ : Mul} (h : s.Is μ) {x d : ℕ} {v : ℤ} (hx : (x : ZMod M1) = (v : ZMod M1)) (hd : (d : ℤ) = |v|) (w : Wall) : (s.add x d w).Is (μ.add v w) := by
  have ad : ∀ {a : ℕ} {b z : ℤ}, (a : ZMod M1) = (b : ZMod M1) → ((Nat.add a (Nat.mul x (zn z)) : ℕ) : ZMod M1) = ((b + v * z : ℤ) : ZMod M1) := fun h => by
    rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, h, hx, zn_cast]; push_cast; ring
  have aa : ∀ {a k : ℕ} {b : ℤ}, (a : ℤ) = b → ((Nat.add a (Nat.mul d k) : ℕ) : ℤ) = b + |v| * k := fun h => by rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, h, hd]
  cases w with
  | turn a k =>
    exact { h with a0 := ad h.a0, a1 := ad h.a1, a2 := ad h.a2, av := aa h.av }
  | flip m₀ m k => exact { h with m0 := ad h.m0, m1 := ad h.m1, m2 := ad h.m2, m3 := ad h.m3, mv := aa h.mv }

theorem sums_spec {d e : ℕ} (he : e < 16) {k : ℕ → Sums → Bool} : ∀ (l : List Wall) (m D : ℕ) (s : Sums) (μ : Mul) (B : ℤ), (∀ w ∈ l, w.Small) → s.Is μ → μ.Le B →
    sums (Nat.add e 1) (Nat.pow 2 e) k l m D s = true →
    ∃ D' s' μ', k D' s' = true ∧ s'.Is μ' ∧ μ'.Le (B + l.length * 2 ^ 22) ∧ ∀ n t u, μ.Holds d n t u → Cell d l n t u → μ'.Holds d n t u
  | [], _, D, s, μ, B, _, hs, hB, h => ⟨D, s, μ, h, hs, by simpa using hB, fun _ _ _ h _ => h⟩
  | w :: l, m, D, s, μ, B, hw, hs, hB, h => by
    have hl : ∀ w ∈ l, w.Small := fun w h => hw w (List.mem_cons_of_mem _ h)
    have h : (match Nat.mod m 2 with
      | 0 => sums (Nat.add e 1) (Nat.pow 2 e) k l (Nat.shiftRight m 1) D s
      | .succ _ => sums (Nat.add e 1) (Nat.pow 2 e) k l (Nat.shiftRight m 1) (Nat.shiftRight D (Nat.add e 1))
          (s.add (Nat.add (fld D (Nat.add e 1) 0) (Nat.mul N1 (Nat.pow 2 e))) (dist (fld D (Nat.add e 1) 0) (Nat.pow 2 e)) w)) = true := h
    split at h
    · obtain ⟨D', s', μ', h1, h2, h3, h4⟩ := sums_spec he l _ _ _ _ _ hl hs hB h
      refine ⟨D', s', μ', h1, h2, ?_, fun n t u g c => h4 n t u g fun w h => c w (List.mem_cons_of_mem _ h)⟩
      have : B + (l.length : ℤ) * 2 ^ 22 ≤ B + ((w :: l).length : ℤ) * 2 ^ 22 := by rw [List.length_cons]; push_cast; linarith
      exact ⟨h3.a0.trans this, h3.a1.trans this, h3.a2.trans this, h3.av.trans this, h3.m0.trans this, h3.m1.trans this,
      h3.m2.trans this, h3.m3.trans this, h3.mv.trans this⟩
    · have fl : fld D (Nat.add e 1) 0 < 2 * 2 ^ e := (fld_lt D (e + 1) 0).trans_eq (by rw [pow_succ, mul_comm])
      have p15 : 2 ^ e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show Nat.pow 2 e = 2 ^ e from rfl] at h
      generalize fld D (Nat.add e 1) 0 = y at h fl
      have hv : |(y : ℤ) - (2 ^ e : ℕ)| ≤ 2 ^ 15 := by rw [abs_le]; generalize 2 ^ e = o at *; constructor <;> omega
      have hx : ((Nat.add y (Nat.mul N1 (2 ^ e)) : ℕ) : ZMod M1) = (((y : ℤ) - (2 ^ e : ℕ) : ℤ) : ZMod M1) := by
        rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, N1_cast]; push_cast; ring
      obtain ⟨D', s', μ', h1, h2, h3, h4⟩ := sums_spec he l _ _ _ _ _ hl (hs.add hx (dist_cast _ _) w) (hB.add hv (hw w List.mem_cons_self)) h
      refine ⟨D', s', μ', h1, h2, ?_, fun n t u g c => h4 n t u (g.add _ (c w List.mem_cons_self)) fun w h => c w (List.mem_cons_of_mem _ h)⟩
      rwa [show B + ((w :: l).length : ℤ) * 2 ^ 22 = B + 128 * 2 ^ 15 + (l.length : ℤ) * 2 ^ 22 by rw [List.length_cons]; push_cast; ring]

theorem Mul.none_is : (⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Sums).Is .none := by constructor <;> simp [Mul.none]
theorem mults_spec {d : ℕ} {W : List Wall} (hW : W.length ≤ 16) (hs : ∀ w ∈ W, w.Small) {e D : ℕ} (he : e < 16) {k : ℕ → Sums → Bool}
    (h : mults W D (Nat.add e 1) (Nat.pow 2 e) k = true) : ∃ D' s μ, k D' s = true ∧ s.Is μ ∧ μ.Le (2 ^ 26) ∧ ∀ n t u, Cell d W n t u → μ.Holds d n t u := by
  have g : ∀ m D, sums (Nat.add e 1) (Nat.pow 2 e) k W m D ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = true →
      ∃ D' s μ, k D' s = true ∧ s.Is μ ∧ μ.Le (2 ^ 26) ∧ ∀ n t u, Cell d W n t u → μ.Holds d n t u := fun m D h => by
    obtain ⟨D', s, μ, h1, h2, h3, h4⟩ := sums_spec he W m D _ _ _ hs Mul.none_is Mul.none_le h
    have : (0 : ℤ) + W.length * 2 ^ 22 ≤ 2 ^ 26 := by have : (W.length : ℤ) ≤ 16 := by exact_mod_cast hW
                                                      linarith
    exact ⟨D', s, μ, h1, h2, ⟨h3.a0.trans this, h3.a1.trans this, h3.a2.trans this, h3.av.trans this, h3.m0.trans this, h3.m1.trans this,
      h3.m2.trans this, h3.m3.trans this, h3.mv.trans this⟩,
      fun n t u => h4 n t u (Mul.none_holds d n t u)⟩
  unfold mults at h
  split at h <;> exact g _ _ h

/-! ### The leaves -/

section
variable {P : Solid} {c D : ℕ} {b : Box} {k : ℕ → Bool}

theorem leafOn_spec {d : ℕ} (hd : d ≤ 2) (hP : P.DigitsOK) {l : List Pt} (hl : l ∈ P.lists) {listed sym : Bool} {n1 n2 ex : ℕ} {pv qv : ℕ → ℤ} {μ : Mul} {al : ℕ} (hc : c < 4) (o : b.Ordered)
    (hH : Hull sym b pv qv) (h1 : (n1 : ZMod M1) = P4 pv) (h2 : (n2 : ZMod M1) = P4 qv) (hμ : μ.Le (2 ^ 26)) (ha : 4096 ≤ al) (ha' : al < 2 ^ 15)
    (hx : (ex : ZMod M1) = P32 fun r v => P.unit * Mz d μ al (nu pv qv) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) |tC c b r| v)
    (h : leafOn ⟨l, P.m⟩ listed c n1 n2 b D ex k = true) :
    let r := Reading.leaf listed l.length (⟨l, P.m⟩ : Points).bits D
    (∃ D', k D' = true) ∧ (∀ i, ∑ s ∈ Finset.range 8, r.γ i s = 0) ∧ ListOK d l P.unit μ al r.γ (fun s => pick l (r.idx s)) c pv qv b := by
  intro r
  have hQ := (P.lists_ok hl).2
  have hne := P.lists_ne hl
  have hν : ∀ i, ∀ v < 4, |nu pv qv i v| ≤ 16384 := fun i => nu_bd hH i
  have hE : ((E4 : ℕ) : ZMod M1) = P4 (nu pv qv 0) := E4_P4
  obtain ⟨C0, C1, C2, h, H⟩ : ∃ C0 C1 C2, (leaf2 ⟨l, P.m⟩ c (Nat.add b.x0 negDen) (Nat.add b.x1 negDen) (Nat.add b.y0 negDen) (Nat.add b.y1 negDen) (Nat.add b.z0 negDen)
      (Nat.add b.z1 negDen) ex
      (crb n1 C2 n2 C1) (crb n2 C0 E4 C2) (crb E4 C1 n1 C0) && k r.D) = true ∧ Conts ⟨l, P.m⟩ r C0 C1 C2 := by
    unfold leafOn at h
    split at h
    · exact contacts_spec (Q := ⟨l, P.m⟩) (Nat.mod_lt _ (by norm_num)) _ l 0 _ (.start _ _) 0 0 0 rfl rfl (Conts.start _ _) h
    · exact contactsAt_spec (Q := ⟨l, P.m⟩) (Nat.mod_lt _ (by norm_num)) _ _ _ (.start _ _) 0 0 0 rfl (Conts.start _ _) h
  rw [Bool.and_eq_true] at h
  refine ⟨⟨_, h.2⟩, H.sum, ?_⟩
  replace h := h.1
  set γ := r.γ
  set x : ℕ → Pt := fun s => pick l (r.idx s)
  have hmem : ∀ s, x s ∈ l := fun s => pick_mem _ hne
  have bγ : ∀ i s, |γ i s| ≤ 7 * 2 ^ 15 := fun i s => (H.bound i s).trans (by have : (0 : ℤ) ≤ r.j := Nat.cast_nonneg r.j; linarith)
  have hm1 := P.m_pos
  have ht : 34 ≤ top := by have := hP.lt_top; omega
  have hT : (2 : ℤ) ^ 90 * P.m + 2 ^ 90 * P.unit < 2 ^ top := by unfold Solid.DigitsOK at hP; rw [← mul_add]; exact_mod_cast hP
  -- the cross products of the view with the contacts and with the matrix
  set e := dd (nu pv qv) (cols x γ) with he
  have cr : ∀ {X : ℤ} {s : ℕ}, (∀ i, |cols x γ i s| ≤ X) → ∀ i, ∀ v < 4, |e i s v| ≤ 32768 * X := by
    intro X s hX i v hv
    have : ∀ i j i' j', |nu pv qv i v * cols x γ j s - nu pv qv i' v * cols x γ j' s| ≤ 32768 * X := fun i j i' j' => by
      have p := abs_le.mp (abs_mul_le (hν i v hv) (hX j)); have q := abs_le.mp (abs_mul_le (hν i' v hv) (hX j'))
      rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]
    rw [he]; unfold dd; split <;> exact this _ _ _ _
  have b0 : ∀ i, ∀ s < 8, ∀ v < 4, |e i s v| ≤ 32768 * (7 * 2 ^ 15) := fun i s hs => cr (fun i => by rw [cols, ite_eq_left hs]; exact bγ i s) i
  have b1 : ∀ i s, ¬ s < 8 → ∀ v < 4, |e i s v| ≤ 32768 * (2 ^ 21 * P.m) := fun i s hs => cr (fun i => by
    rw [cols, ite_eq_right hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (7 * 2 ^ 15 * (P.m : ℤ)) fun t _ => abs_mul_le (bγ i t) ?_).trans
      (by simp only [Finset.card_range, nsmul_eq_mul]; push_cast; omega))
    rw [Int.abs_eq_natAbs]; exact_mod_cast hQ.coord_le (hmem t) (s - 8)) i
  have bd : ∀ i, ∀ s < 11, ∀ v < 4, |e i s v| < bias s := by
    intro i s _ v hv
    unfold bias
    split
    · next hs => exact (b0 i s hs v hv).trans_lt (by norm_num)
    · next hs => refine (b1 i s hs v hv).trans_lt ?_; push_cast; linarith
  have c0 := H.c0.trans (cols_cast hQ hmem H.sum 0)
  have c1 := H.c1.trans (cols_cast hQ hmem H.sum 1)
  have c2 := H.c2.trans (cols_cast hQ hmem H.sum 2)
  have e0 : crb n1 C2 n2 C1 = pk (top + 1) 44 fun k => (e 0 (k / 4) (k % 4) + bias (k / 4)).toNat := crb_spec ht h1 h2 c1 c2 (bd 0)
  have e1 : crb n2 C0 E4 C2 = pk (top + 1) 44 fun k => (e 1 (k / 4) (k % 4) + bias (k / 4)).toNat := crb_spec ht h2 hE c2 c0 (bd 1)
  have e2 : crb E4 C1 n1 C0 = pk (top + 1) 44 fun k => (e 2 (k / 4) (k % 4) + bias (k / 4)).toNat := crb_spec ht hE h1 c0 c1 (bd 2)
  have d8 : ∀ i, ∀ s < 8, ∀ v, e i s v = dd (nu pv qv) γ i s v := fun i s hs v => by
    rw [he]; unfold dd cols; simp only [hs, ite_true]
  have dw : ∀ i l, e i (8 + l) = ww (nu pv qv) γ x i l := fun i l => by
    funext v
    rw [he]; unfold ww dd cols
    simp only [show ¬ 8 + l < 8 by omega, ite_false, show 8 + l - 8 = l by omega]
    split <;> rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have wx : ∀ i l, l < 3 → ((wmat (pk (top + 1) 44 fun k => (e i (k / 4) (k % 4) + bias (k / 4)).toNat) l : ℕ) : ZMod M1) = P4 (ww (nu pv qv) γ x i l) :=
    fun i l hl => (wmat_spec ht (bd i) hl).trans (by rw [dw])
  have hs : ∀ i v, ∑ s ∈ Finset.range 8, e i s v = 0 := fun i v => by
    rw [Finset.sum_congr rfl fun s hs => d8 i s (Finset.mem_range.mp hs) v]
    unfold dd; split <;> rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H.sum, H.sum] <;> ring
  obtain ⟨m, hm, bm, em⟩ := supp_spec hQ hne hm1 (by unfold Solid.DigitsOK at hP; dsimp only; omega) (d := e) (fun i s hs v hv => (b0 i s hs v hv).trans_lt (by norm_num)) hs
  refine ⟨m, fun s hs v hv y hy => ?_, ?_⟩
  · have := hm s hs v hv y hy; rwa [d8 0 s hs, d8 1 s hs, d8 2 s hs] at this
  rw [e0, e1, e2] at h
  unfold leaf2 test1 at h
  rw [dirs_spec ht (bd 0), dirs_spec ht (bd 1), dirs_spec ht (bd 2)] at h
  refine test2_spec hc o (ww (nu pv qv) γ x) (fun v => ∑ s ∈ Finset.range 8, m s v) (wx 0 0 (by norm_num)) (wx 1 1 (by norm_num)) (wx 2 2 (by norm_num)) (wx 0 1 (by norm_num))
    (wx 1 0 (by norm_num)) (wx 0 2 (by norm_num)) (wx 2 0 (by norm_num)) (wx 1 2 (by norm_num)) (wx 2 1 (by norm_num)) em _ hx (E := 2 ^ 90 * P.unit)
    (by exact_mod_cast hm1) (fun i l v hv => ?_) bm (fun r _ v hv => ?_) hT h
  · rw [← dw]; exact (b1 i (8 + l) (by omega) v hv).trans (by linarith)
  · have d := cC_bd (c := c) o r
    exact (abs_mul_le (Nat.abs_cast P.unit).le (Mz_bd hd hμ ha ha' (fun i => hν i v hv) d.1 (d.2 0) (d.2 1) (d.2 2))).trans_eq (mul_comm _ _)

theorem leaf_spec {d : ℕ} (hd : d ≤ 2) (hP : P.DigitsOK) {sym : Bool} {W : List Wall} {n1 n2 ex : ℕ} {pv qv : ℕ → ℤ} {μ : Mul} {al : ℕ} (hc : c < 4) (o : b.Ordered) (hH : Hull sym b pv qv)
    (h1 : (n1 : ZMod M1) = P4 pv) (h2 : (n2 : ZMod M1) = P4 qv) (hμ : μ.Le (2 ^ 26)) (ha : 4096 ≤ al) (ha' : al < 2 ^ 15)
    (hμ0 : ∀ n t u, Cell d W n t u → μ.Holds d n t u)
    (hx : (ex : ZMod M1) = P32 fun r v => P.unit * Mz d μ al (nu pv qv) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) |tC c b r| v)
    (h : leaf P c n1 n2 b D ex k = true) : (∃ D', k D' = true) ∧ LeafOK P d W c pv qv b := by
  have hs := fun {l : List Pt} (hl : l ∈ P.lists) {k : ℕ → Bool} => leafOn_spec (k := k) (D := D) (listed := P.listed) hd hP hl hc o hH h1 h2 hμ ha ha' hx
  have he : ∀ {l : List Pt}, l ∈ P.lists → Reading.leaf P.listed l.length (⟨l, P.m⟩ : Points).bits D = Reading.leaf P.listed P.pts.length P.bits D :=
    fun hl => by unfold Points.bits; rw [(P.lists_ok hl).1]
  unfold leaf at h
  rw [Bool.and_eq_true] at h
  have hmore : ∀ (L : List (List Pt)), L.rec true (fun l _ rec => leafOn ⟨l, P.m⟩ P.listed c n1 n2 b D ex (fun _ => true) && rec) = true →
      ∀ l ∈ L, leafOn ⟨l, P.m⟩ P.listed c n1 n2 b D ex (fun _ => true) = true := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [Bool.and_eq_true] at hL
      exact List.forall_mem_cons.mpr ⟨hL.1, ih hL.2⟩
  have h0 := hs List.mem_cons_self h.2
  refine ⟨h0.1, μ, al, ha, hμ0, _, (Reading.leaf P.listed P.pts.length P.bits D).idx, h0.2.1, fun l hl => ?_⟩
  rcases List.mem_cons.mp hl with rfl | hl'
  · exact h0.2.2
  · have := (hs hl (hmore _ h.1 l hl')).2.2
    rwa [he hl] at this

theorem sqs_cast {d R : ℕ} {pv qv : ℕ → ℤ} (h : (R : ZMod M1) = P4 fun v => pv v ^ 2 + qv v ^ 2) :
    ((sqs d R : ℕ) : ZMod M1) = P4 fun v => d * (nu pv qv 0 v ^ 2 + nu pv qv 1 v ^ 2 + nu pv qv 2 v ^ 2) := by
  show ((d * (denSq * one4 + R) : ℕ) : ZMod M1) = _
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, h, one4_cast]
  unfold P4 denSq nu; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

theorem leafA_spec (hP : P.DigitsOK) {sym : Bool} (d : ℕ) (hd : d ≤ 2) (W : List Wall) (hc : c < 4) (o : b.Ordered) (h : leafA P sym c D k b = true) :
    (∃ D', k D' = true) ∧ ∃ pv qv, Hull sym b pv qv ∧ LeafOK P d W c pv qv b := by
  obtain ⟨pv, qv, n1, n2, R, h, hH, h1, h2, _⟩ := views_spec o h
  have := leaf_spec hd hP (W := W) (μ := .none) (al := 4096) hc o hH h1 h2 (by constructor <;> simp [Mul.none]) le_rfl (by norm_num) (fun n t u _ => Mul.none_holds d n t u)
    (by simp [Mz, Mul.none, ← P32_zero]) h
  exact ⟨this.1, pv, qv, hH, this.2⟩

theorem leafB_spec (hP : P.DigitsOK) {S : Symmetry} (hc : c < 4) (o : b.Ordered) (h : leafB P S c D k b = true) :
    (∃ D', k D' = true) ∧ ∃ pv qv, Hull S.sorted b pv qv ∧ LeafOK P S.rad S.walls c pv qv b := by
  obtain ⟨pv, qv, n1, n2, R, h, hH, h1, h2, hR⟩ := views_spec o h
  obtain ⟨T, U0, U1, U2, AT, h, hT, hU0, hU1, hU2, hA⟩ := lins_spec hc h
  obtain ⟨D', s, μ, h, hs, hμ, hμ0⟩ := mults_spec (d := S.rad) S.small.1 S.small.2 (Nat.mod_lt _ (by norm_num)) h
  have hal := slope_le S.rad (i := Nat.mod D' 16) (Nat.mod_lt _ (by norm_num))
  have := leaf_spec S.rad_le hP hc o hH h1 h2 hμ hal.1 hal.2 hμ0
    (by rw [natMul, Nat.cast_mul, ext_spec (ν := nu pv qv) hs rfl h1 h2 (sqs_cast hR) hT hU0 hU1 hU2 hA, ← P32_smul, Int.cast_natCast]) h
  exact ⟨this.1, pv, qv, hH, this.2⟩

end

end

end Compact.Kernel

end
