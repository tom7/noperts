module

public import Compact.Contacts
public import Compact.Corners

@[expose] public section

/-!
# What a successful test says, as integer inequalities for each corner

`leafA_spec`, `leafB_spec`: if the test of a leaf succeeds, there are contacts and multipliers such that finitely many integer inequalities hold (`LeafOK`). Here nothing is packed any more.
-/

namespace Compact.Kernel

set_option exponentiation.threshold 100000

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

/-- The multipliers. -/
structure Mul where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  al : ℕ

/-- No multipliers. -/
def Mul.none : Mul := ⟨0, 0, 0, 0, 4096⟩

structure Mul.Valid (μ : Mul) : Prop where
  b0 : |μ.v0| ≤ 2 ^ 15
  b1 : |μ.v1| ≤ 2 ^ 15
  b2 : |μ.v2| ≤ 2 ^ 15
  b3 : |μ.v3| ≤ 2 ^ 15
  bal : 4096 ≤ μ.al
  bal' : μ.al < 12288

/-- The contribution of the multipliers; `at'` stands for `|t|`. -/
def Mz (μ : Mul) (ν : ℕ → ℕ → ℤ) (t u0 u1 u2 at' : ℤ) (v : ℕ) : ℤ :=
  536870912 * ((u0 + (u1 + u2)) * (μ.v0 * 16384) + (t * ((μ.v3 - μ.v2) * ν 0 v + ((μ.v1 - μ.v3) * ν 1 v + (μ.v2 - μ.v1) * ν 2 v)) +
    (u0 * ((μ.v1 - μ.v3) * ν 2 v + -((μ.v2 - μ.v1) * ν 1 v)) + (u1 * ((μ.v2 - μ.v1) * ν 0 v + -((μ.v3 - μ.v2) * ν 2 v)) +
      u2 * ((μ.v3 - μ.v2) * ν 1 v + -((μ.v1 - μ.v3) * ν 0 v)))))) +
  -at' * ((8796093022208 * |μ.v0| + 268435456 * (|μ.v1| + (|μ.v2| + |μ.v3|)) * (268435456 / μ.al + 1 : ℕ)) +
    (|μ.v1| + (|μ.v2| + |μ.v3|)) * μ.al * (2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)))

/-- The integer inequalities of a leaf: `γ` are the contacts, `x` their vertices, and `m` bounds the outer supports. -/
def LeafOK (P : Solid) (sym : Bool) (c : ℕ) (pv qv : ℕ → ℤ) (b : Box) : Prop :=
  ∃ μ : Mul, μ.Valid ∧ (sym = false → μ = .none) ∧ ∃ (γ : ℕ → ℕ → ℤ) (x : ℕ → Pt), (∀ i, ∑ s ∈ Finset.range 8, γ i s = 0) ∧ (∀ s, x s ∈ P.pts) ∧
    ∃ m : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, ∀ y ∈ P.pts,
        dd (nu pv qv) γ 0 s v * coord 0 y + dd (nu pv qv) γ 1 s v * coord 1 y + dd (nu pv qv) γ 2 s v * coord 2 y ≤ m s v) ∧
      (∀ v < 4, (c ≠ 1 → ww (nu pv qv) γ x 0 0 v - ww (nu pv qv) γ x 1 1 v - ww (nu pv qv) γ x 2 2 v - ∑ s ∈ Finset.range 8, m s v - 1 ≤ 0) ∧
        (c ≠ 2 → ww (nu pv qv) γ x 1 1 v - ww (nu pv qv) γ x 0 0 v - ww (nu pv qv) γ x 2 2 v - ∑ s ∈ Finset.range 8, m s v - 1 ≤ 0) ∧
        (c ≠ 3 → ww (nu pv qv) γ x 2 2 v - ww (nu pv qv) γ x 0 0 v - ww (nu pv qv) γ x 1 1 v - ∑ s ∈ Finset.range 8, m s v - 1 ≤ 0)) ∧
      ∀ r < 8, ∀ v < 4,
        0 ≤ P.unit * Mz μ (nu pv qv) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) |tC c b r| v +
          32768 * Fz (ww (nu pv qv) γ x) (fun v => ∑ s ∈ Finset.range 8, m s v) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) v

/-- The four corner views hull all views of the box; with `sym`, those with `q ≤ p`. -/
structure Hull (sym : Bool) (b : Box) (pv qv : ℕ → ℤ) : Prop where
  bp : ∀ v < 4, |pv v| ≤ 16384
  bq : ∀ v < 4, |qv v| ≤ 16384
  hull : ∀ x y : ℝ, (b.p0 : ℝ) - 16384 ≤ x → x ≤ (b.p1 : ℝ) - 16384 → (b.q0 : ℝ) - 16384 ≤ y → y ≤ (b.q1 : ℝ) - 16384 → (sym = true → y ≤ x) →
    ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v ∈ Finset.range 4, w v = 1 ∧ ∑ v ∈ Finset.range 4, w v * pv v = x ∧ ∑ v ∈ Finset.range 4, w v * qv v = y

/-- Four values. -/
def f4 (x0 x1 x2 x3 : ℤ) (v : ℕ) : ℤ := match v with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

theorem P4_f4 (x0 x1 x2 x3 : ℤ) : P4 (f4 x0 x1 x2 x3) = x0 + Bz (ZMod M1) * x1 + Bz (ZMod M1) ^ 2 * x2 + Bz (ZMod M1) ^ 3 * x3 := by
  unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; ring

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

theorem E4_cast : ((E4 : ℕ) : ZMod M1) = 16384 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
  unfold E4; rw [Nat.cast_mul, S_cast, one4_cast]

theorem pack_cast (x0 x1 c0 c1 : ℕ) : ((pack x0 x1 c0 c1 : ℕ) : ZMod M1) =
    -(16384 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3)) + (x0 * c0 + x1 * c1) := by
  show ((nE4 + (x0 * c0 + x1 * c1) : ℕ) : ZMod M1) = _
  unfold nE4; push_cast; rw [N1_cast, E4_cast]; ring

theorem packsq_cast (x0 x1 c0 c1 : ℕ) : ((packsq x0 x1 c0 c1 : ℕ) : ZMod M1) = ((x0 : ZMod M1) - 16384) ^ 2 * c0 + ((x1 : ZMod M1) - 16384) ^ 2 * c1 := by
  have h : ∀ x : ℕ, ((dist x S : ℕ) : ZMod M1) * ((dist x S : ℕ) : ZMod M1) = ((x : ZMod M1) - 16384) ^ 2 := by
    intro x
    rw [← Int.cast_natCast (R := ZMod M1), dist_cast, ← Int.cast_mul, abs_mul_abs_self]; unfold S; push_cast; ring
  show ((dist x0 S * dist x0 S * c0 + dist x1 S * dist x1 S * c1 : ℕ) : ZMod M1) = _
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

theorem nu_bd {sym : Bool} {b : Box} {pv qv : ℕ → ℤ} (h : Hull sym b pv qv) (i : ℕ) : ∀ v < 4, |nu pv qv i v| ≤ 16384 := by
  intro v hv; unfold nu; split
  · norm_num
  · exact h.bp v hv
  · exact h.bq v hv

/-! ### The multipliers -/

theorem Mz_bd {μ : Mul} (hμ : μ.Valid) {ν : ℕ → ℕ → ℤ} {t u0 u1 u2 : ℤ} {v : ℕ} (hν : ∀ i, |ν i v| ≤ 16384) (bt : |t| ≤ 16384) (b0 : |u0| ≤ 16384) (b1 : |u1| ≤ 16384)
    (b2 : |u2| ≤ 16384) : |Mz μ ν t u0 u1 u2 |t| v| ≤ 2 ^ 83 := by
  have d : ∀ {x y : ℤ}, |x| ≤ 2 ^ 15 → |y| ≤ 2 ^ 15 → |x - y| ≤ 2 ^ 16 := fun h1 h2 => by
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have m0 := d hμ.b3 hμ.b2; have m1 := d hμ.b1 hμ.b3; have m2 := d hμ.b2 hμ.b1
  have cr : ∀ {x y : ℤ}, |x| ≤ 2 ^ 16 * 16384 → |y| ≤ 2 ^ 16 * 16384 → |x + -y| ≤ 2 ^ 31 := fun h1 h2 => by
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have su : |u0 + (u1 + u2)| ≤ 2 ^ 16 := by rw [abs_le] at *; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]
  have a0 := abs_le.mp (abs_mul_le su (abs_mul_le hμ.b0 (show |(16384 : ℤ)| ≤ 16384 by norm_num)))
  have nm : |(μ.v3 - μ.v2) * ν 0 v + ((μ.v1 - μ.v3) * ν 1 v + (μ.v2 - μ.v1) * ν 2 v)| ≤ 2 ^ 32 := by
    have h0 := abs_le.mp (abs_mul_le m0 (hν 0)); have h1 := abs_le.mp (abs_mul_le m1 (hν 1)); have h2 := abs_le.mp (abs_mul_le m2 (hν 2))
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  have a1 := abs_le.mp (abs_mul_le bt nm)
  have a2 := abs_le.mp (abs_mul_le b0 (cr (abs_mul_le m1 (hν 2)) (abs_mul_le m2 (hν 1))))
  have a3 := abs_le.mp (abs_mul_le b1 (cr (abs_mul_le m2 (hν 0)) (abs_mul_le m0 (hν 2))))
  have a4 := abs_le.mp (abs_mul_le b2 (cr (abs_mul_le m0 (hν 1)) (abs_mul_le m1 (hν 0))))
  have hn : |(|μ.v1| + (|μ.v2| + |μ.v3|))| ≤ 2 ^ 17 := by
    rw [abs_of_nonneg (by positivity)]; linarith [hμ.b1, hμ.b2, hμ.b3]
  have hdiv : |((268435456 / μ.al + 1 : ℕ) : ℤ)| ≤ 2 ^ 17 := by
    have : 268435456 / μ.al ≤ 268435456 / 4096 := Nat.div_le_div_left hμ.bal (by norm_num)
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 268435456 / μ.al + 1 ≤ 2 ^ 17)
  have hal : |(μ.al : ℤ)| ≤ 2 ^ 14 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hμ.bal'.le.trans (by norm_num)
  have hsq : |2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)| ≤ 2 ^ 31 := by
    have s0 := abs_le.mp (abs_mul_le (hν 0) (hν 0)); have s1 := abs_le.mp (abs_mul_le (hν 1) (hν 1)); have s2 := abs_le.mp (abs_mul_le (hν 2) (hν 2))
    rw [abs_le]; constructor <;> nlinarith [s0.1, s0.2, s1.1, s1.2, s2.1, s2.2]
  have k0 : |(|μ.v0|)| ≤ 2 ^ 15 := by rw [abs_abs]; exact hμ.b0
  have k1 := abs_le.mp (abs_mul_le (abs_mul_le (show |(268435456 : ℤ)| ≤ 268435456 by norm_num) hn) hdiv)
  have k2 := abs_le.mp (abs_mul_le (abs_mul_le hn hal) hsq)
  have k0 := abs_le.mp k0
  have K : |(8796093022208 * |μ.v0| + 268435456 * (|μ.v1| + (|μ.v2| + |μ.v3|)) * (268435456 / μ.al + 1 : ℕ)) +
    (|μ.v1| + (|μ.v2| + |μ.v3|)) * μ.al * (2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2))| ≤ 2 ^ 65 := by
    rw [abs_le]; constructor <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]
  have a5 := abs_le.mp (abs_mul_le (show |(-|t|)| ≤ 16384 by rw [abs_neg, abs_abs]; exact bt) K)
  unfold Mz
  rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

theorem ext_spec {n1 n2 nq m0 m1 m2 v0 av0 av T U0 U1 U2 AT : ℕ} {μ : Mul} {ν : ℕ → ℕ → ℤ} {t u0 u1 u2 a : ℕ → ℤ} (h0 : ν 0 = fun _ => 16384) (h1 : (n1 : ZMod M1) = P4 (ν 1))
    (h2 : (n2 : ZMod M1) = P4 (ν 2)) (hnn : (nq : ZMod M1) = P4 fun v => 2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2))
    (hm0 : (m0 : ZMod M1) = ((μ.v3 - μ.v2 : ℤ) : ZMod M1)) (hm1 : (m1 : ZMod M1) = ((μ.v1 - μ.v3 : ℤ) : ZMod M1)) (hm2 : (m2 : ZMod M1) = ((μ.v2 - μ.v1 : ℤ) : ZMod M1))
    (hv : (v0 : ZMod M1) = (μ.v0 : ZMod M1)) (hv0 : (av0 : ℤ) = |μ.v0|) (hav : (av : ℤ) = |μ.v1| + (|μ.v2| + |μ.v3|))
    (hT : (T : ZMod M1) = P8 t) (hU0 : (U0 : ZMod M1) = P8 u0) (hU1 : (U1 : ZMod M1) = P8 u1) (hU2 : (U2 : ZMod M1) = P8 u2) (hA : (AT : ZMod M1) = P8 a) :
    ((ext n1 n2 nq m0 m1 m2 v0 av0 av μ.al T U0 U1 U2 AT : ℕ) : ZMod M1) = P32 fun r v => Mz μ ν (t r) (u0 r) (u1 r) (u2 r) (a r) v := by
  have hE : ((E4 : ℕ) : ZMod M1) = P4 (ν 0) := by rw [h0]; exact E4_P4
  have e0 : ((Nat.mul v0 E4 : ℕ) : ZMod M1) = P4 fun _ => μ.v0 * 16384 := by rw [natMul, Nat.cast_mul, hv, E4_P4, P4_smul]
  have e1 : ∀ {m n : ℕ} {z : ℤ} {g : ℕ → ℤ}, (m : ZMod M1) = (z : ZMod M1) → (n : ZMod M1) = P4 g → ((Nat.mul m n : ℕ) : ZMod M1) = P4 fun v => z * g v := fun a b => by
    rw [natMul, Nat.cast_mul, a, b, P4_smul]
  have e2 : ((Nat.add (Nat.mul (Nat.add (Nat.mul 8796093022208 av0) (Nat.mul (Nat.mul SS av) (Nat.add (Nat.div SS μ.al) 1))) one4) (Nat.mul (Nat.mul av μ.al) nq) : ℕ) : ZMod M1) =
      P4 fun v => (8796093022208 * |μ.v0| + 268435456 * (|μ.v1| + (|μ.v2| + |μ.v3|)) * (268435456 / μ.al + 1 : ℕ)) +
        (|μ.v1| + (|μ.v2| + |μ.v3|)) * μ.al * (2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)) := by
    rw [← hv0, ← hav]
    show (((8796093022208 * av0 + 268435456 * av * (268435456 / μ.al + 1)) * one4 + av * μ.al * nq : ℕ) : ZMod M1) = _
    generalize 268435456 / μ.al + 1 = be
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul (av * μ.al), hnn, one4_cast]
    unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have e3 : ((Nat.mul N1 AT : ℕ) : ZMod M1) = P8 fun r => -a r := by
    rw [natMul, Nat.cast_mul, N1_cast, hA]; have := P8_smul (-1) a; push_cast at this; rw [this]; congr 1; funext r; ring
  have k := fun f => P32_smul 536870912 f
  push_cast at k
  unfold ext
  rw [natAdd (Nat.mul 536870912 _), natMul 536870912, natMul (Nat.mul N1 AT), Nat.cast_add, Nat.cast_mul (Nat.mul N1 AT), e2, e3, Nat.cast_mul]
  simp only [natAdd, natMul T, natMul U0, natMul U1, natMul U2, natMul (U0 + (U1 + U2)), Nat.cast_add, Nat.cast_mul, sb_cast, e0, e1 hm0 hE, e1 hm1 h1, e1 hm2 h2, e1 hm1 h2, e1 hm2 h1, e1 hm2 hE,
    e1 hm0 h2, e1 hm0 h1, e1 hm1 hE, hT, hU0, hU1, hU2, P4_neg, P4_add, P8_add, P8_mul, P32_add, Nat.cast_ofNat, k]
  rfl

theorem fld_lt (D b i : ℕ) : fld D b i < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)

theorem mult_spec {n1 n2 nq T U0 U1 U2 AT : ℕ} {ν : ℕ → ℕ → ℤ} {t u0 u1 u2 a : ℕ → ℤ} (C e : ℕ) (hw : e < 16) (h0 : ν 0 = fun _ => 16384) (h1 : (n1 : ZMod M1) = P4 (ν 1))
    (h2 : (n2 : ZMod M1) = P4 (ν 2)) (hnn : (nq : ZMod M1) = P4 fun v => 2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2))
    (hT : (T : ZMod M1) = P8 t) (hU0 : (U0 : ZMod M1) = P8 u0) (hU1 : (U1 : ZMod M1) = P8 u1) (hU2 : (U2 : ZMod M1) = P8 u2) (hA : (AT : ZMod M1) = P8 a) :
    ∃ μ : Mul, μ.Valid ∧ ((mult n1 n2 nq C (Nat.add e 1) (Nat.pow 2 e) T U0 U1 U2 AT : ℕ) : ZMod M1) = P32 fun r v => Mz μ ν (t r) (u0 r) (u1 r) (u2 r) (a r) v := by
  unfold mult
  have p15 : 2 ^ e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have fl : ∀ i, fld C (Nat.add e 1) i < 2 * 2 ^ e := fun i => (fld_lt C (e + 1) i).trans_eq (by rw [pow_succ, mul_comm])
  have hal : Nat.mod (Nat.shiftRight C (Nat.mul 4 (Nat.add e 1))) 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [show ∀ x, Nat.add 6656 (Nat.mul 320 x) = 6656 + 320 * x from fun _ => rfl, show Nat.pow 2 e = 2 ^ e from rfl]
  generalize Nat.mod (Nat.shiftRight C (Nat.mul 4 (Nat.add e 1))) 16 = al' at hal
  have f0 := fl 0; have f1 := fl 1; have f2 := fl 2; have f3 := fl 3
  generalize 2 ^ e = o at *
  generalize fld C (Nat.add e 1) 0 = y0 at *; generalize fld C (Nat.add e 1) 1 = y1 at *; generalize fld C (Nat.add e 1) 2 = y2 at *
  generalize fld C (Nat.add e 1) 3 = y3 at *
  have dv : ∀ y y' : ℕ, ((Nat.add y (Nat.mul N1 y') : ℕ) : ZMod M1) = (((y : ℤ) - o - ((y' : ℤ) - o) : ℤ) : ZMod M1) := fun y y' => by
    rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, N1_cast]; push_cast; ring
  refine ⟨⟨(y0 : ℤ) - o, (y1 : ℤ) - o, (y2 : ℤ) - o, (y3 : ℤ) - o, 6656 + 320 * al'⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ext_spec (μ := ⟨(y0 : ℤ) - o, (y1 : ℤ) - o, (y2 : ℤ) - o, (y3 : ℤ) - o, 6656 + 320 * al'⟩) h0 h1 h2 hnn (dv y3 y2) (dv y1 y3) (dv y2 y1) ?_ (dist_cast y0 o) ?_
    hT hU0 hU1 hU2 hA⟩
  · show |(y0 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega
  · show |(y1 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega
  · show |(y2 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega
  · show |(y3 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega
  · show 4096 ≤ 6656 + 320 * al'; omega
  · show 6656 + 320 * al' < 12288; omega
  · rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, N1_cast]; push_cast; ring
  · rw [natAdd, natAdd, Nat.cast_add, Nat.cast_add, dist_cast, dist_cast, dist_cast]

/-! ### The leaves -/

section
variable {P : Solid} {c D : ℕ} {b : Box} {k : ℕ → Bool}

theorem leaf_spec {sym : Bool} {n1 n2 ex : ℕ} {pv qv : ℕ → ℤ} {μ : Mul} (hc : c < 4) (o : b.Ordered) (hH : Hull sym b pv qv)
    (h1 : (n1 : ZMod M1) = P4 pv) (h2 : (n2 : ZMod M1) = P4 qv) (hμ : μ.Valid) (hμ0 : sym = false → μ = .none)
    (hx : (ex : ZMod M1) = P32 fun r v => P.unit * Mz μ (nu pv qv) (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) |tC c b r| v)
    (h : leaf P c n1 n2 b D ex k = true) : (∃ D', k D' = true) ∧ LeafOK P sym c pv qv b := by
  have hν : ∀ i, ∀ v < 4, |nu pv qv i v| ≤ 16384 := fun i => nu_bd hH i
  have hE : ((E4 : ℕ) : ZMod M1) = P4 (nu pv qv 0) := E4_P4
  have h0 := pick_mem (Nat.mod (Nat.shiftRight D P.pts.length) (Nat.pow 2 P.bits)) P.pts_ne
  unfold leaf at h
  obtain ⟨x, γ, j, D', C0, C1, C2, h, H⟩ := contacts_spec (Nat.mod_lt _ (by norm_num)) _ P.pts (fun _ h => h) _ 7 _ 0 0 0 (fun _ => pick P.pts _) (fun _ _ => 0) rfl le_rfl
    ⟨by simp, by simp, by simp, fun _ => h0, by simp, by simp, by simp⟩ h
  rw [Bool.and_eq_true] at h
  refine ⟨⟨D', h.2⟩, ?_⟩
  replace h := h.1
  have bγ : ∀ i s, |γ i s| ≤ 7 * 2 ^ 15 := fun i s => (H.bound i s).trans (by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith)
  -- the cross products of the view with the contacts and with the matrix
  set e := dd (nu pv qv) (cols x γ) with he
  have cr : ∀ {X : ℤ} {s : ℕ}, (∀ i, |cols x γ i s| ≤ X) → ∀ i, ∀ v < 4, |e i s v| ≤ 32768 * X := by
    intro X s hX i v hv
    have : ∀ i j i' j', |nu pv qv i v * cols x γ j s - nu pv qv i' v * cols x γ j' s| ≤ 32768 * X := fun i j i' j' => by
      have p := abs_le.mp (abs_mul_le (hν i v hv) (hX j)); have q := abs_le.mp (abs_mul_le (hν i' v hv) (hX j'))
      rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]
    rw [he]; unfold dd; split <;> exact this _ _ _ _
  have b0 : ∀ i, ∀ s < 8, ∀ v < 4, |e i s v| ≤ 32768 * (7 * 2 ^ 15) := fun i s hs => cr (fun i => by rw [cols, ite_eq_left hs]; exact bγ i s) i
  have b1 : ∀ i s, ¬ s < 8 → ∀ v < 4, |e i s v| ≤ 32768 * 2 ^ 41 := fun i s hs => cr (fun i => by
    rw [cols, ite_eq_right hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (7 * 2 ^ 15 * 2 ^ 20) fun t _ => abs_mul_le (bγ i t) ?_).trans (by norm_num))
    have := P.coord_le (H.mem t) (s - 8); have := P.hm
    rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (coord (s - 8) (x t)).natAbs ≤ 2 ^ 20)) i
  have bd : ∀ i, ∀ s < 11, ∀ v < 4, |e i s v| < bias s := by
    intro i s _ v hv
    unfold bias
    split
    · next hs => exact (b0 i s hs v hv).trans_lt (by norm_num)
    · next hs => exact (b1 i s hs v hv).trans_lt (by norm_num)
  have c0 := H.c0.trans (cols_cast H.mem H.sum 0)
  have c1 := H.c1.trans (cols_cast H.mem H.sum 1)
  have c2 := H.c2.trans (cols_cast H.mem H.sum 2)
  have e0 : crb n1 C2 n2 C1 = pk 112 44 fun k => (e 0 (k / 4) (k % 4) + bias (k / 4)).toNat := crb_spec h1 h2 c1 c2 (bd 0)
  have e1 : crb n2 C0 E4 C2 = pk 112 44 fun k => (e 1 (k / 4) (k % 4) + bias (k / 4)).toNat := crb_spec h2 hE c2 c0 (bd 1)
  have e2 : crb E4 C1 n1 C0 = pk 112 44 fun k => (e 2 (k / 4) (k % 4) + bias (k / 4)).toNat := crb_spec hE h1 c0 c1 (bd 2)
  have d8 : ∀ i, ∀ s < 8, ∀ v, e i s v = dd (nu pv qv) γ i s v := fun i s hs v => by
    rw [he]; unfold dd cols; simp only [hs, ite_true]
  have dw : ∀ i l, e i (8 + l) = ww (nu pv qv) γ x i l := fun i l => by
    funext v
    rw [he]; unfold ww dd cols
    simp only [show ¬ 8 + l < 8 by omega, ite_false, show 8 + l - 8 = l by omega]
    split <;> rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have wx : ∀ i l, l < 3 → ((wmat (pk 112 44 fun k => (e i (k / 4) (k % 4) + bias (k / 4)).toNat) l : ℕ) : ZMod M1) = P4 (ww (nu pv qv) γ x i l) :=
    fun i l hl => (wmat_spec (bd i) hl).trans (by rw [dw])
  have hs : ∀ i v, ∑ s ∈ Finset.range 8, e i s v = 0 := fun i v => by
    rw [Finset.sum_congr rfl fun s hs => d8 i s (Finset.mem_range.mp hs) v]
    unfold dd; split <;> rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H.sum, H.sum] <;> ring
  obtain ⟨m, hm, bm, em⟩ := supp_spec (P := P) (d := e) (fun i s hs v hv => (b0 i s hs v hv).trans_lt (by norm_num)) hs
  refine ⟨μ, hμ, hμ0, γ, x, H.sum, H.mem, m, fun s hs v hv y hy => ?_, ?_⟩
  · have := hm s hs v hv y hy; rwa [d8 0 s hs, d8 1 s hs, d8 2 s hs] at this
  rw [e0, e1, e2] at h
  unfold leaf2 test1 at h
  rw [dirs_spec (bd 0), dirs_spec (bd 1), dirs_spec (bd 2)] at h
  refine test2_spec hc o (ww (nu pv qv) γ x) (fun v => ∑ s ∈ Finset.range 8, m s v) (wx 0 0 (by norm_num)) (wx 1 1 (by norm_num)) (wx 2 2 (by norm_num)) (wx 0 1 (by norm_num))
    (wx 1 0 (by norm_num)) (wx 0 2 (by norm_num)) (wx 2 0 (by norm_num)) (wx 1 2 (by norm_num)) (wx 2 1 (by norm_num)) em _ hx (fun i l v hv => ?_) bm (fun r _ v hv => ?_) h
  · rw [← dw]; exact (b1 i (8 + l) (by omega) v hv).trans (by norm_num)
  · have d := cC_bd (c := c) o r
    have hu : |(P.unit : ℤ)| ≤ 2 ^ 17 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast P.hunit
    exact (abs_mul_le hu (Mz_bd hμ (fun i => hν i v hv) d.1 (d.2 0) (d.2 1) (d.2 2))).trans (by norm_num)

theorem sqs_cast {R : ℕ} {pv qv : ℕ → ℤ} (h : (R : ZMod M1) = P4 fun v => pv v ^ 2 + qv v ^ 2) :
    ((sqs R : ℕ) : ZMod M1) = P4 fun v => 2 * (nu pv qv 0 v ^ 2 + nu pv qv 1 v ^ 2 + nu pv qv 2 v ^ 2) := by
  show ((2 * (SS * one4 + R) : ℕ) : ZMod M1) = _
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, h, one4_cast]
  unfold P4 SS nu; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

theorem leafA_spec {sym : Bool} (hc : c < 4) (o : b.Ordered) (h : leafA P sym c D k b = true) :
    (∃ D', k D' = true) ∧ ∃ pv qv, Hull sym b pv qv ∧ LeafOK P sym c pv qv b := by
  obtain ⟨pv, qv, n1, n2, R, h, hH, h1, h2, _⟩ := views_spec o h
  have := leaf_spec (μ := .none) hc o hH h1 h2 ⟨by simp [Mul.none], by simp [Mul.none], by simp [Mul.none], by simp [Mul.none], by simp [Mul.none], by simp [Mul.none]⟩ (fun _ => rfl) (by simp [Mz, Mul.none, ← P32_zero]) h
  exact ⟨this.1, pv, qv, hH, this.2⟩

theorem leafB_spec (hc : c < 4) (o : b.Ordered) (h : leafB P c D k b = true) : (∃ D', k D' = true) ∧ ∃ pv qv, Hull true b pv qv ∧ LeafOK P true c pv qv b := by
  obtain ⟨pv, qv, n1, n2, R, h, hH, h1, h2, hR⟩ := views_spec o h
  obtain ⟨T, U0, U1, U2, AT, h, hT, hU0, hU1, hU2, hA⟩ := lins_spec hc h
  obtain ⟨μ, hμ, hx⟩ := mult_spec (ν := nu pv qv) (Nat.shiftRight D 4) (Nat.mod D 16) (Nat.mod_lt _ (by norm_num)) rfl h1 h2 (sqs_cast hR) hT hU0 hU1 hU2 hA
  have := leaf_spec hc o hH h1 h2 hμ (fun h => absurd h (by decide)) (by rw [natMul, Nat.cast_mul, hx, ← P32_smul, Int.cast_natCast]) h
  exact ⟨this.1, pv, qv, hH, this.2⟩

end

end Compact.Kernel

end
