module

public import CompactSeptopert.Contacts

@[expose] public section

/-!
# What a successful test says, as integer inequalities for each corner

`leafA_spec`, `leafB_spec`, `leafC_spec`: if the test of a leaf succeeds, there are contacts and multipliers such that finitely many integer inequalities hold (`LeafOK`,
`OutOK`). Here nothing is packed any more.
-/

namespace CompactSeptopert.Kernel

set_option exponentiation.threshold 100000

/-! ### The corners -/

/-- The corner views, with shifted coordinates. -/
def nu (f : ℕ) (pv qv : ℕ → ℤ) (i v : ℕ) : ℤ := match (i + f) % 3 with | 0 => 16384 | 1 => pv v | _ => qv v

/-- Coordinate `i` of `n × c_s` for the corner view `v`. -/
def dd (ν γ : ℕ → ℕ → ℤ) (i s v : ℕ) : ℤ :=
  match i with
  | 0 => ν 1 v * γ 2 s - ν 2 v * γ 1 s
  | 1 => ν 2 v * γ 0 s - ν 0 v * γ 2 s
  | _ => ν 0 v * γ 1 s - ν 1 v * γ 0 s

/-- The matrix `∑ d_s x_sᵀ`, for the vertices plus 7. -/
def ww (ν γ : ℕ → ℕ → ℤ) (i l v : ℕ) : ℤ := ∑ s ∈ Finset.range 8, dd ν γ i s v * vt l s

/-- The value of `a` (or `x`) at the four corners of the rectangle. -/
def ca (a0 a1 : ℕ) (c : ℕ) : ℤ := if c % 2 = 0 then a0 - 16384 else a1 - 16384
def cb (b0 b1 : ℕ) (c : ℕ) : ℤ := if c < 2 then b0 - 16384 else b1 - 16384

/-- The products for the two ends and the polar form. -/
def T3 (x0 x1 y0 y1 j : ℕ) : ℕ := match j with | 0 => x0 * y0 | 1 => x1 * y1 | _ => x0 * y1 + x1 * y0

/-- The multipliers. -/
structure Mul where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  l8 : ℕ
  l9 : ℕ
  al : ℕ

structure Mul.Valid (μ : Mul) : Prop where
  b0 : |μ.v0| ≤ 2 ^ 15
  b1 : |μ.v1| ≤ 2 ^ 15
  b2 : |μ.v2| ≤ 2 ^ 15
  b3 : |μ.v3| ≤ 2 ^ 15
  b8 : μ.l8 < 2 ^ 16
  b9 : μ.l9 < 2 ^ 16
  bal : 4096 ≤ μ.al
  bal' : μ.al < 12288

def gT (μ : Mul) (ν : ℕ → ℕ → ℤ) (v : ℕ) : ℤ :=
  268435456 * (2 * (-|μ.v0| * 16384 + (ν 0 v * (μ.v3 - μ.v2) + (ν 1 v * (μ.v1 - μ.v3) + ν 2 v * (μ.v2 - μ.v1)))) -
    (|μ.v1| + (|μ.v2| + |μ.v3|)) * (268435456 / μ.al + 1 : ℕ)) - (|μ.v1| + (|μ.v2| + |μ.v3|)) * μ.al * (2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2))

def gS (σ : ℤ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (a b : ℤ) (v : ℕ) : ℤ :=
  σ * 32768 * (μ.v0 * 16384 * (16384 + (a + b)) + (16384 * ((μ.v1 - μ.v3) * ν 2 v - (μ.v2 - μ.v1) * ν 1 v) +
    (a * ((μ.v2 - μ.v1) * ν 0 v - (μ.v3 - μ.v2) * ν 2 v) + b * ((μ.v3 - μ.v2) * ν 1 v - (μ.v1 - μ.v3) * ν 0 v))))

/-- The additional coefficients of `t²`, `t r`, `r²`; `ch` is `q - p`. -/
def ex2 (kind : ℕ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (ch : ℕ → ℤ) (v : ℕ) : ℤ := if kind = 0 then gT μ ν v + 268435456 * (μ.l9 * ch v) else 0
def exr (kind : ℕ) (σ : ℤ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (ch : ℕ → ℤ) (a b : ℤ) (v : ℕ) : ℤ :=
  if kind = 0 then gS σ μ ν a b v + 268435456 * (μ.l8 * ch v) else gT μ ν v + 268435456 * (μ.l8 * ch v)
def exs (kind : ℕ) (σ : ℤ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (ch : ℕ → ℤ) (a b : ℤ) (v : ℕ) : ℤ :=
  if kind = 0 then 0 else gS σ μ ν a b v + 268435456 * (μ.l9 * ch v)

/-- The ends for `t` and for `r`. -/
def tE (kind r : ℕ) : ℕ := if kind = 0 then 16384 else r
def rE (kind r : ℕ) : ℕ := if kind = 0 then r else 16384

/-- The integer inequalities of a leaf. -/
def LeafOK (f kind : ℕ) (σ : ℤ) (pv qv : ℕ → ℤ) (a0 a1 b0 b1 r0 r1 : ℕ) : Prop :=
  ∃ μ : Mul, μ.Valid ∧ ∃ γ : ℕ → ℕ → ℤ, (∀ i, ∑ s ∈ Finset.range 8, γ i s = 0) ∧ (∃ i < 3, ∃ s < 8, ∀ v < 4, 0 < dd (nu f pv qv) γ i s v) ∧
    ∃ m : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, ∀ j < 8, dd (nu f pv qv) γ 0 s v * vt 0 j + dd (nu f pv qv) γ 1 s v * vt 1 j + dd (nu f pv qv) γ 2 s v * vt 2 j ≤ m s v) ∧
      ∀ k < 4, ∀ j < 3, ∀ c < 4, ∀ v < 4,
        (T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1) j : ℤ) *
          ((k % 2 : ℕ) * (((a1 - a0) * (a1 - a0) : ℕ) * (ww (nu f pv qv) γ 1 1 v - ww (nu f pv qv) γ 0 0 v - ww (nu f pv qv) γ 2 2 v - ∑ s ∈ Finset.range 8, m s v)) +
            (k / 2 : ℕ) * (((b1 - b0) * (b1 - b0) : ℕ) * (ww (nu f pv qv) γ 2 2 v - ww (nu f pv qv) γ 0 0 v - ww (nu f pv qv) γ 1 1 v - ∑ s ∈ Finset.range 8, m s v))) ≤
        2 * (T3 (tE kind r0) (tE kind r1) (tE kind r0) (tE kind r1) j *
              (ex2 kind μ (nu f pv qv) (fun v => qv v - pv v) v + cU (ww (nu f pv qv) γ) (fun v => ∑ s ∈ Finset.range 8, m s v) v) +
            T3 (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1) j *
              (exr kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1 c) (cb b0 b1 c) v + cR σ (ww (nu f pv qv) γ) (ca a0 a1 c) (cb b0 b1 c) v) +
            T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1) j *
              (exs kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1 c) (cb b0 b1 c) v +
                cS (ww (nu f pv qv) γ) (fun v => ∑ s ∈ Finset.range 8, m s v) (ca a0 a1 c) (cb b0 b1 c) v))

/-- The integer inequalities for a box outside of the cell. -/
def OutOK (f kind : ℕ) (σ : ℤ) (pv qv : ℕ → ℤ) (a0 a1 b0 b1 r0 r1 : ℕ) : Prop :=
  ∃ μ : Mul, μ.Valid ∧ ∀ j < 3, ∀ c < 4, ∀ v < 4,
    1 ≤ 2 * (T3 (tE kind r0) (tE kind r1) (tE kind r0) (tE kind r1) j * ex2 kind μ (nu f pv qv) (fun v => qv v - pv v) v +
            T3 (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1) j * exr kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1 c) (cb b0 b1 c) v +
            T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1) j * exs kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1 c) (cb b0 b1 c) v)

/-- The four corner views hull all views of the box with `q ≤ p`. -/
structure Hull (p0 p1 q0 q1 : ℕ) (pv qv : ℕ → ℤ) : Prop where
  bp : ∀ v < 4, |pv v| ≤ 16384
  bq : ∀ v < 4, |qv v| ≤ 16384
  hull : ∀ x y : ℝ, (p0 : ℝ) - 16384 ≤ x → x ≤ (p1 : ℝ) - 16384 → (q0 : ℝ) - 16384 ≤ y → y ≤ (q1 : ℝ) - 16384 → y ≤ x →
    ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v ∈ Finset.range 4, w v = 1 ∧ ∑ v ∈ Finset.range 4, w v * pv v = x ∧ ∑ v ∈ Finset.range 4, w v * qv v = y

theorem exists_lerp {l u v : ℝ} (h1 : l ≤ v) (h2 : v ≤ u) : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ v = l + x * (u - l) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h3 | h3
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · refine ⟨(v - l) / (u - l), by apply div_nonneg <;> linarith, (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have : u - l ≠ 0 := by linarith
    field_simp; ring

/-- Four values. -/
def f4 (x0 x1 x2 x3 : ℤ) (v : ℕ) : ℤ := match v with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

theorem P4_f4 (x0 x1 x2 x3 : ℤ) : P4 (f4 x0 x1 x2 x3) = x0 + Bz (ZMod M1) * x1 + Bz (ZMod M1) ^ 2 * x2 + Bz (ZMod M1) ^ 3 * x3 := by
  unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; ring

theorem f4_forall {x0 x1 x2 x3 : ℤ} {Q : ℤ → Prop} (h0 : Q x0) (h1 : Q x1) (h2 : Q x2) (h3 : Q x3) : ∀ v < 4, Q (f4 x0 x1 x2 x3 v) := by
  intro v hv; interval_cases v <;> assumption

theorem hull4 {p0 p1 q0 q1 : ℕ} {P0 P1 P2 P3 Q0 Q1 Q2 Q3 : ℤ} (a0 : |P0| ≤ 16384) (a1 : |P1| ≤ 16384) (a2 : |P2| ≤ 16384) (a3 : |P3| ≤ 16384)
    (b0 : |Q0| ≤ 16384) (b1 : |Q1| ≤ 16384) (b2 : |Q2| ≤ 16384) (b3 : |Q3| ≤ 16384)
    (h : ∀ x y : ℝ, (p0 : ℝ) - 16384 ≤ x → x ≤ (p1 : ℝ) - 16384 → (q0 : ℝ) - 16384 ≤ y → y ≤ (q1 : ℝ) - 16384 → y ≤ x →
      ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ (1 - α) * (1 - β) * P0 + α * (1 - β) * P1 + (1 - α) * β * P2 + α * β * P3 = x ∧
        (1 - α) * (1 - β) * Q0 + α * (1 - β) * Q1 + (1 - α) * β * Q2 + α * β * Q3 = y) :
    Hull p0 p1 q0 q1 (f4 P0 P1 P2 P3) (f4 Q0 Q1 Q2 Q3) := by
  refine ⟨f4_forall (Q := fun x => |x| ≤ 16384) a0 a1 a2 a3, f4_forall (Q := fun x => |x| ≤ 16384) b0 b1 b2 b3, fun x y h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨α, β, hα, hα', hβ, hβ', hx, hy⟩ := h x y h1 h2 h3 h4 h5
  have : 0 ≤ 1 - α := by linarith
  have : 0 ≤ 1 - β := by linarith
  refine ⟨fun v => match v with | 0 => (1 - α) * (1 - β) | 1 => α * (1 - β) | 2 => (1 - α) * β | _ => α * β, fun v => ?_, ?_, ?_, ?_⟩
  · dsimp only; split <;> positivity
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; rw [← hx]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; rw [← hy]; ring

theorem S_cast : ((S : ℕ) : ZMod M1) = 16384 := by unfold S; norm_num
theorem E4_cast : ((E4 : ℕ) : ZMod M1) = 16384 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
  unfold E4; rw [Nat.cast_mul, S_cast, one4_cast]

theorem pack_cast (x0 x1 c0 c1 : ℕ) : ((pack x0 x1 c0 c1 : ℕ) : ZMod M1) =
    -(16384 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3)) + (x0 * c0 + x1 * c1) := by
  show ((nE4 + (x0 * c0 + x1 * c1) : ℕ) : ZMod M1) = _
  unfold nE4; push_cast; rw [N1_cast, E4_cast]; ring

theorem dist_cast (x o : ℕ) : ((dist x o : ℕ) : ℤ) = |(x : ℤ) - o| := by
  show (((x - o) + (o - x) : ℕ) : ℤ) = _
  rcases le_total x o with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

theorem packsq_cast (x0 x1 c0 c1 : ℕ) : ((packsq x0 x1 c0 c1 : ℕ) : ZMod M1) = ((x0 : ZMod M1) - 16384) ^ 2 * c0 + ((x1 : ZMod M1) - 16384) ^ 2 * c1 := by
  have h : ∀ x : ℕ, ((dist x S : ℕ) : ZMod M1) * ((dist x S : ℕ) : ZMod M1) = ((x : ZMod M1) - 16384) ^ 2 := by
    intro x
    rw [← Int.cast_natCast (R := ZMod M1), dist_cast, ← Int.cast_mul, abs_mul_abs_self]; unfold S; push_cast; ring
  show ((dist x0 S * dist x0 S * c0 + dist x1 S * dist x1 S * c1 : ℕ) : ZMod M1) = _
  push_cast; rw [h, h]

theorem views_spec {p0 p1 q0 q1 : ℕ} (hp : p0 ≤ p1) (hp1 : p1 ≤ 32768) (hq : q0 ≤ q1) (hq1 : q1 ≤ 32768) {k : ℕ → ℕ → ℕ → Bool} (h : views p0 p1 q0 q1 k = true) :
    ∃ pv qv P Q R, k P Q R = true ∧ Hull p0 p1 q0 q1 pv qv ∧ (P : ZMod M1) = P4 pv ∧ (Q : ZMod M1) = P4 qv ∧
      (R : ZMod M1) = P4 fun v => pv v ^ 2 + qv v ^ 2 := by
  have bd : ∀ {x : ℕ}, x ≤ 32768 → |(x : ℤ) - 16384| ≤ 16384 := fun h => by rw [abs_le]; constructor <;> omega
  have bp0 := bd (hp.trans hp1); have bp1 := bd hp1; have bq0 := bd (hq.trans hq1); have bq1 := bd hq1
  have sq4 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ℤ, (P4 fun v => f4 x0 x1 x2 x3 v ^ 2 + f4 y0 y1 y2 y3 v ^ 2) =
      ((x0 : ZMod M1) ^ 2 + (y0 : ZMod M1) ^ 2) + Bz (ZMod M1) * ((x1 : ZMod M1) ^ 2 + (y1 : ZMod M1) ^ 2) + Bz (ZMod M1) ^ 2 * ((x2 : ZMod M1) ^ 2 + (y2 : ZMod M1) ^ 2) +
        Bz (ZMod M1) ^ 3 * ((x3 : ZMod M1) ^ 2 + (y3 : ZMod M1) ^ 2) := by
    intros; unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero, f4]; push_cast; ring
  unfold views at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    refine ⟨f4 (q0 - 16384) (p1 - 16384) (q1 - 16384) (p1 - 16384), f4 (q0 - 16384) (q0 - 16384) (q1 - 16384) (q1 - 16384), _, _, _, h,
      hull4 bq0 bp1 bq1 bp1 bq0 bq0 bq1 bq1 fun x y h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_⟩
    · obtain ⟨β, hβ, hβ', e⟩ := exists_lerp h3 h4
      obtain ⟨α, hα, hα', e'⟩ := exists_lerp h5 h2
      refine ⟨α, β, hα, hα', hβ, hβ', ?_, ?_⟩ <;> push_cast
      · rw [e', e]; ring
      · rw [e]; ring
    · rw [P4_f4, natAdd, natMul, Nat.cast_add, Nat.cast_mul, pack_cast]; unfold p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
    · rw [P4_f4, pack_cast]; unfold q1c q0c; push_cast; rw [X1_cast, X2_cast]; ring
    · rw [sq4, natAdd, natAdd, Nat.cast_add, Nat.cast_add, packsq_cast, packsq_cast, packsq_cast]
      unfold q1c q0c p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
  · split at h
    · next hc =>
      refine ⟨f4 (p0 - 16384) (p1 - 16384) (p0 - 16384) (p1 - 16384), f4 (q0 - 16384) (q0 - 16384) (p0 - 16384) (p1 - 16384), _, _, _, h,
        hull4 bp0 bp1 bp0 bp1 bq0 bq0 bp0 bp1 fun x y h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_⟩
      · obtain ⟨α, hα, hα', e⟩ := exists_lerp h1 h2
        obtain ⟨β, hβ, hβ', e'⟩ := exists_lerp h3 h5
        refine ⟨α, β, hα, hα', hβ, hβ', ?_, ?_⟩ <;> push_cast
        · rw [e]; ring
        · rw [e', e]; ring
      · rw [P4_f4, pack_cast]; unfold p1c p0c; push_cast; rw [X1_cast, X2_cast]; ring
      · rw [P4_f4, natAdd, natMul, Nat.cast_add, Nat.cast_mul, pack_cast]; unfold q0c; push_cast; rw [X1_cast, X2_cast, X3_cast]; ring
      · rw [sq4, natAdd, natAdd, Nat.cast_add, Nat.cast_add, packsq_cast, packsq_cast, packsq_cast]
        unfold q0c p1c p0c; push_cast; rw [X1_cast, X2_cast, X3_cast]; ring
    · refine ⟨f4 (p0 - 16384) (p1 - 16384) (p0 - 16384) (p1 - 16384), f4 (q0 - 16384) (q0 - 16384) (q1 - 16384) (q1 - 16384), _, _, _, h,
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

theorem shft_spec {f : ℕ} (hf : f < 3) {P Q : ℕ} {pv qv : ℕ → ℤ} (hP : (P : ZMod M1) = P4 pv) (hQ : (Q : ZMod M1) = P4 qv) {k : ℕ → ℕ → ℕ → Bool}
    (h : shft f E4 P Q k = true) :
    ∃ n0 n1 n2, k n0 n1 n2 = true ∧ (n0 : ZMod M1) = P4 (nu f pv qv 0) ∧ (n1 : ZMod M1) = P4 (nu f pv qv 1) ∧ (n2 : ZMod M1) = P4 (nu f pv qv 2) := by
  have hE : ((E4 : ℕ) : ZMod M1) = P4 fun _ => 16384 := by
    rw [E4_cast]; unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  interval_cases f
  · exact ⟨_, _, _, h, hE, hP, hQ⟩
  · exact ⟨_, _, _, h, hP, hQ, hE⟩
  · exact ⟨_, _, _, h, hQ, hE, hP⟩

theorem nu_bd {f p0 p1 q0 q1 : ℕ} {pv qv : ℕ → ℤ} (h : Hull p0 p1 q0 q1 pv qv) (i : ℕ) : ∀ v < 4, |nu f pv qv i v| ≤ 16384 := by
  intro v hv; unfold nu; split
  · norm_num
  · exact h.bp v hv
  · exact h.bq v hv

theorem nu_sq {f : ℕ} (hf : f < 3) (pv qv : ℕ → ℤ) (v : ℕ) :
    nu f pv qv 0 v ^ 2 + nu f pv qv 1 v ^ 2 + nu f pv qv 2 v ^ 2 = 268435456 + (pv v ^ 2 + qv v ^ 2) := by
  interval_cases f <;> simp [nu] <;> ring

/-! ### The multipliers -/

theorem P16_zero : (0 : ZMod M1) = P16 fun _ _ => 0 := by unfold P16; simp

theorem gT_bd {μ : Mul} (hμ : μ.Valid) {ν : ℕ → ℕ → ℤ} {v : ℕ} (hν : ∀ i, |ν i v| ≤ 16384) : |gT μ ν v| ≤ 2 ^ 75 := by
  have d : ∀ {x y : ℤ}, |x| ≤ 2 ^ 15 → |y| ≤ 2 ^ 15 → |x - y| ≤ 2 ^ 16 := fun h1 h2 => by
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e0 := abs_le.mp (abs_mul_le (hν 0) (d hμ.b3 hμ.b2)); have e1 := abs_le.mp (abs_mul_le (hν 1) (d hμ.b1 hμ.b3)); have e2 := abs_le.mp (abs_mul_le (hν 2) (d hμ.b2 hμ.b1))
  have s0 := abs_le.mp (abs_mul_le (hν 0) (hν 0)); have s1 := abs_le.mp (abs_mul_le (hν 1) (hν 1)); have s2 := abs_le.mp (abs_mul_le (hν 2) (hν 2))
  have hn : |(|μ.v1| + (|μ.v2| + |μ.v3|))| ≤ 3 * 2 ^ 15 := by
    rw [abs_of_nonneg (by positivity)]; linarith [hμ.b1, hμ.b2, hμ.b3]
  have hdiv : 268435456 / μ.al + 1 ≤ 65537 := by
    have : 268435456 / μ.al ≤ 268435456 / 4096 := Nat.div_le_div_left hμ.bal (by norm_num)
    omega
  have hdiv' : |((268435456 / μ.al + 1 : ℕ) : ℤ)| ≤ 65537 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hdiv
  have hal : |(μ.al : ℤ)| ≤ 12288 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hμ.bal'.le
  have hsq : |2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)| ≤ 2 ^ 31 := by
    rw [abs_le]; constructor <;> nlinarith [s0.1, s0.2, s1.1, s1.2, s2.1, s2.2]
  have k1 := abs_le.mp (abs_mul_le hn hdiv'); have k2 := abs_le.mp (abs_mul_le (abs_mul_le hn hal) hsq)
  have h0 := hμ.b0; have h0' := abs_nonneg μ.v0
  unfold gT
  generalize (|μ.v1| + (|μ.v2| + |μ.v3|)) * ((268435456 / μ.al + 1 : ℕ) : ℤ) = K1 at *
  generalize (|μ.v1| + (|μ.v2| + |μ.v3|)) * (μ.al : ℤ) * (2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)) = K2 at *
  rw [abs_le]; constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, k1.1, k1.2, k2.1, k2.2]

theorem gS_bd {σ : ℤ} (hσ : |σ| ≤ 1) {μ : Mul} (hμ : μ.Valid) {ν : ℕ → ℕ → ℤ} {v : ℕ} (hν : ∀ i, |ν i v| ≤ 16384) {a b : ℤ} (ha : |a| ≤ 16384) (hb : |b| ≤ 16384) :
    |gS σ μ ν a b v| ≤ 2 ^ 75 := by
  have d : ∀ {x y : ℤ}, |x| ≤ 2 ^ 15 → |y| ≤ 2 ^ 15 → |x - y| ≤ 2 ^ 16 := fun h1 h2 => by
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have d' : ∀ {x y : ℤ}, |x| ≤ 2 ^ 16 * 16384 → |y| ≤ 2 ^ 16 * 16384 → |x - y| ≤ 2 ^ 31 := fun h1 h2 => by
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hab : |16384 + (a + b)| ≤ 2 ^ 16 := by rw [abs_le] at *; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have c1 := d hμ.b3 hμ.b2; have c2 := d hμ.b1 hμ.b3; have c3 := d hμ.b2 hμ.b1
  have e0 := abs_le.mp (abs_mul_le hσ (abs_mul_le hμ.b0 hab))
  have e1 := abs_le.mp (abs_mul_le hσ (d' (abs_mul_le c2 (hν 2)) (abs_mul_le c3 (hν 1))))
  have e2 := abs_le.mp (abs_mul_le hσ (abs_mul_le ha (d' (abs_mul_le c3 (hν 0)) (abs_mul_le c1 (hν 2)))))
  have e3 := abs_le.mp (abs_mul_le hσ (abs_mul_le hb (d' (abs_mul_le c1 (hν 1)) (abs_mul_le c2 (hν 0)))))
  have : gS σ μ ν a b v = 536870912 * (σ * (μ.v0 * (16384 + (a + b)))) + 536870912 * (σ * ((μ.v1 - μ.v3) * ν 2 v - (μ.v2 - μ.v1) * ν 1 v)) +
      32768 * (σ * (a * ((μ.v2 - μ.v1) * ν 0 v - (μ.v3 - μ.v2) * ν 2 v))) + 32768 * (σ * (b * ((μ.v3 - μ.v2) * ν 1 v - (μ.v1 - μ.v3) * ν 0 v))) := by unfold gS; ring
  rw [this, abs_le]; constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- The additional coefficients, packed. -/
structure Exts (kind : ℕ) (σ : ℤ) (μ : Mul) (ν : ℕ → ℕ → ℤ) (ch : ℕ → ℤ) (α β : ℕ → ℤ) (x2 xr y2 : ℕ) : Prop where
  h2 : (x2 : ZMod M1) = P16 fun _ v => ex2 kind μ ν ch v
  hr : (xr : ZMod M1) = P16 fun c v => exr kind σ μ ν ch (α c) (β c) v
  hs : (y2 : ZMod M1) = P16 fun c v => exs kind σ μ ν ch (α c) (β c) v

theorem ex_bd {kind : ℕ} {σ : ℤ} (hσ : |σ| ≤ 1) {μ : Mul} (hμ : μ.Valid) {ν : ℕ → ℕ → ℤ} {ch : ℕ → ℤ} {v : ℕ} (hν : ∀ i, |ν i v| ≤ 16384) (hch : |ch v| ≤ 32768)
    {a b : ℤ} (ha : |a| ≤ 16384) (hb : |b| ≤ 16384) :
    |ex2 kind μ ν ch v| ≤ 2 ^ 76 ∧ |exr kind σ μ ν ch a b v| ≤ 2 ^ 76 ∧ |exs kind σ μ ν ch a b v| ≤ 2 ^ 76 := by
  have t := abs_le.mp (gT_bd hμ hν)
  have s := abs_le.mp (gS_bd hσ hμ hν ha hb)
  have l : ∀ {l : ℕ}, l < 2 ^ 16 → |(l : ℤ)| ≤ 2 ^ 16 := fun h => by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h.le
  have a8 := abs_le.mp (abs_mul_le (l hμ.b8) hch); have a9 := abs_le.mp (abs_mul_le (l hμ.b9) hch)
  unfold ex2 exr exs
  refine ⟨?_, ?_, ?_⟩ <;> split
  · rw [abs_le]; constructor <;> linarith [t.1, t.2, a9.1, a9.2]
  · norm_num
  · rw [abs_le]; constructor <;> linarith [s.1, s.2, a8.1, a8.2]
  · rw [abs_le]; constructor <;> linarith [t.1, t.2, a8.1, a8.2]
  · norm_num
  · rw [abs_le]; constructor <;> linarith [s.1, s.2, a9.1, a9.2]

theorem P4_mul4 (c : ℤ) : ((E4 : ℕ) : ZMod M1) * (c : ZMod M1) = P4 fun _ => c * 16384 := by
  rw [E4_cast]; unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

theorem gamT_spec {n0 n1 n2 nn m0 m1 m2 nv0 nv : ℕ} {μ : Mul} {ν : ℕ → ℕ → ℤ} (h0 : (n0 : ZMod M1) = P4 (ν 0)) (h1 : (n1 : ZMod M1) = P4 (ν 1))
    (h2 : (n2 : ZMod M1) = P4 (ν 2)) (hnn : (nn : ZMod M1) = P4 fun v => 2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2))
    (hm0 : (m0 : ZMod M1) = ((μ.v3 - μ.v2 : ℤ) : ZMod M1)) (hm1 : (m1 : ZMod M1) = ((μ.v1 - μ.v3 : ℤ) : ZMod M1)) (hm2 : (m2 : ZMod M1) = ((μ.v2 - μ.v1 : ℤ) : ZMod M1))
    (hv0 : (nv0 : ZMod M1) = ((-|μ.v0| : ℤ) : ZMod M1)) (hv : (nv : ZMod M1) = ((-(|μ.v1| + (|μ.v2| + |μ.v3|)) : ℤ) : ZMod M1)) :
    ((gamT n0 n1 n2 nn m0 m1 m2 nv0 nv μ.al : ℕ) : ZMod M1) = P16 fun _ v => gT μ ν v := by
  have hd : Nat.add (Nat.div SS μ.al) 1 = 268435456 / μ.al + 1 := rfl
  unfold gamT
  rw [hd]
  have key : ∀ (x : ℕ) (g : ℕ → ℤ), (x : ZMod M1) = P4 g → ((Nat.mul oneab x : ℕ) : ZMod M1) = P16 fun _ v => g v := by
    intro x g h; rw [natMul, Nat.cast_mul, h, oneab_PR, PR_mul]; simp only [one_mul]
  have key' : ∀ be : ℕ, ((Nat.add (Nat.mul SS (Nat.add (Nat.mul 2 (Nat.add (Nat.mul nv0 E4) (Nat.add (Nat.mul n0 m0) (Nat.add (Nat.mul n1 m1) (Nat.mul n2 m2)))))
      (Nat.mul (Nat.mul nv be) one4))) (Nat.mul (Nat.mul nv μ.al) nn) : ℕ) : ZMod M1) =
      P4 fun v => 268435456 * (2 * (-|μ.v0| * 16384 + (ν 0 v * (μ.v3 - μ.v2) + (ν 1 v * (μ.v1 - μ.v3) + ν 2 v * (μ.v2 - μ.v1)))) -
    (|μ.v1| + (|μ.v2| + |μ.v3|)) * (be : ℕ)) - (|μ.v1| + (|μ.v2| + |μ.v3|)) * μ.al * (2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)) := by
    intro be
    simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, h0, h1, h2, hnn, hm0, hm1, hm2, hv0, hv, E4_cast, one4_cast]
    generalize |μ.v0| = w0; generalize |μ.v1| + (|μ.v2| + |μ.v3|) = w1
    unfold P4 SS
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  exact key _ (gT μ ν) (key' (268435456 / μ.al + 1))

theorem gamS_spec {sg n0 n1 n2 m0 m1 m2 v0 A B : ℕ} {σ : ℤ} {μ : Mul} {ν : ℕ → ℕ → ℤ} {α β : ℕ → ℤ} (hsg : (sg : ZMod M1) = (σ : ZMod M1))
    (h0 : (n0 : ZMod M1) = P4 (ν 0)) (h1 : (n1 : ZMod M1) = P4 (ν 1)) (h2 : (n2 : ZMod M1) = P4 (ν 2))
    (hm0 : (m0 : ZMod M1) = ((μ.v3 - μ.v2 : ℤ) : ZMod M1)) (hm1 : (m1 : ZMod M1) = ((μ.v1 - μ.v3 : ℤ) : ZMod M1)) (hm2 : (m2 : ZMod M1) = ((μ.v2 - μ.v1 : ℤ) : ZMod M1))
    (hv0 : (v0 : ZMod M1) = (μ.v0 : ZMod M1)) (hA : (A : ZMod M1) = PR α) (hB : (B : ZMod M1) = PR β) :
    ((gamS sg n0 n1 n2 m0 m1 m2 v0 A B : ℕ) : ZMod M1) = P16 fun c v => gS σ μ ν (α c) (β c) v := by
  have hE : ((E4 : ℕ) : ZMod M1) = P4 fun _ => 16384 := by
    rw [E4_cast]; unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have e1 : ((Nat.mul v0 E4 : ℕ) : ZMod M1) = P4 fun _ => μ.v0 * 16384 := by rw [natMul, Nat.cast_mul, hv0, hE, P4_smul]
  have e2 : ((Nat.add oneabS (Nat.add A B) : ℕ) : ZMod M1) = PR fun c => 16384 + (α c + β c) := by
    rw [natAdd, natAdd, Nat.cast_add, Nat.cast_add, hA, hB, oneabS_PR, PR_add, PR_add]
  have cr : ∀ {m m' n n' : ℕ} {z z' : ℤ} {g g' : ℕ → ℤ}, (m : ZMod M1) = (z : ZMod M1) → (m' : ZMod M1) = (z' : ZMod M1) → (n : ZMod M1) = P4 g → (n' : ZMod M1) = P4 g' →
      ((sb (Nat.mul m n) (Nat.mul m' n') : ℕ) : ZMod M1) = P4 fun v => z * g v - z' * g' v := by
    intro m m' n n' z z' g g' a b c d
    rw [sb_cast, natMul, natMul, Nat.cast_mul, Nat.cast_mul, a, b, c, d, P4_smul, P4_smul, P4_neg, P4_add]; congr 1
  show ((sg * S2' * (Nat.mul v0 E4 * Nat.add oneabS (Nat.add A B) + (oneabS * sb (Nat.mul m1 n2) (Nat.mul m2 n1) +
    (A * sb (Nat.mul m2 n0) (Nat.mul m0 n2) + B * sb (Nat.mul m0 n1) (Nat.mul m1 n0)))) : ℕ) : ZMod M1) = _
  have : (((σ * 32768 : ℤ)) : ZMod M1) = σ * (S2' : ℕ) := by unfold S2'; push_cast; ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, e1, e2, cr hm1 hm2 h2 h1, cr hm2 hm0 h0 h2,
    cr hm0 hm1 h1 h0, oneabS_PR, hA, hB, hsg, mul_comm (P4 _), PR_mul, PR_mul, PR_mul, PR_mul, P16_add, P16_add, P16_add, ← this, P16_smul]
  congr 1; funext c v; unfold gS; ring

theorem fld_lt (D b i : ℕ) : fld D b i < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)

theorem mults_spec {kind sg n0 n1 n2 nn P Q a0 a1 b0 b1 D : ℕ} {σ : ℤ} {ν : ℕ → ℕ → ℤ} {pv qv α β : ℕ → ℤ} (hk : kind < 2) (hsg : (sg : ZMod M1) = (σ : ZMod M1))
    (h0 : (n0 : ZMod M1) = P4 (ν 0)) (h1 : (n1 : ZMod M1) = P4 (ν 1)) (h2 : (n2 : ZMod M1) = P4 (ν 2))
    (hnn : (nn : ZMod M1) = P4 fun v => 2 * (ν 0 v ^ 2 + ν 1 v ^ 2 + ν 2 v ^ 2)) (hP : (P : ZMod M1) = P4 pv) (hQ : (Q : ZMod M1) = P4 qv)
    (hA : ((Nat.add (Nat.mul (Nat.add a0 nS) a0c) (Nat.mul (Nat.add a1 nS) a1c) : ℕ) : ZMod M1) = PR α)
    (hB : ((Nat.add (Nat.mul (Nat.add b0 nS) b0c) (Nat.mul (Nat.add b1 nS) b1c) : ℕ) : ZMod M1) = PR β) {k : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : mults kind sg n0 n1 n2 nn P Q a0 a1 b0 b1 D k = true) :
    ∃ D' x2 xr y2 μ, k D' x2 xr y2 = true ∧ μ.Valid ∧ Exts kind σ μ ν (fun v => qv v - pv v) α β x2 xr y2 := by
  unfold mults mult mult1 at h
  revert h
  have hw : D % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [show Nat.mod D 16 = D % 16 from rfl]
  generalize D % 16 = e at hw
  generalize Nat.shiftRight D 4 = C
  generalize Nat.shiftRight D (Nat.add 23 (Nat.mul 6 e)) = D'
  have p15 : 2 ^ e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have fl : ∀ i, fld C (Nat.add e 1) i < 2 * 2 ^ e := fun i => (fld_lt C (e + 1) i).trans_eq (by rw [pow_succ, mul_comm])
  have hal : Nat.mod (Nat.shiftRight C (Nat.mul 6 (Nat.add e 1))) 8192 < 8192 := Nat.mod_lt _ (by norm_num)
  have al_eq : ∀ x, Nat.add 4096 x = 4096 + x := fun _ => rfl
  rw [al_eq]
  generalize Nat.mod (Nat.shiftRight C (Nat.mul 6 (Nat.add e 1))) 8192 = al' at hal
  have f0 := fl 0; have f1 := fl 1; have f2 := fl 2; have f3 := fl 3; have f4 := fl 4; have f5 := fl 5
  rw [show Nat.pow 2 e = 2 ^ e from rfl]
  generalize 2 ^ e = o at *
  generalize fld C (Nat.add e 1) 0 = y0 at *; generalize fld C (Nat.add e 1) 1 = y1 at *; generalize fld C (Nat.add e 1) 2 = y2 at *
  generalize fld C (Nat.add e 1) 3 = y3 at *; generalize fld C (Nat.add e 1) 4 = y4 at *; generalize fld C (Nat.add e 1) 5 = y5 at *
  intro h
  let μ : Mul := ⟨(y0 : ℤ) - o, (y1 : ℤ) - o, (y2 : ℤ) - o, (y3 : ℤ) - o, y4, y5, 4096 + al'⟩
  have hμ : μ.Valid := ⟨by show |(y0 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega, by show |(y1 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega,
    by show |(y2 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega, by show |(y3 : ℤ) - o| ≤ _; rw [abs_le]; constructor <;> omega,
    by show y4 < _; omega, by show y5 < _; omega, by show 4096 ≤ 4096 + al'; omega, by show 4096 + al' < 12288; omega⟩
  have v : ∀ y : ℕ, ((Nat.add y (Nat.mul N1 o) : ℕ) : ZMod M1) = (((y : ℤ) - o : ℤ) : ZMod M1) := fun y => by
    rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, N1_cast]; push_cast; ring
  have dv : ∀ y y' : ℕ, ((sb (Nat.add y (Nat.mul N1 o)) (Nat.add y' (Nat.mul N1 o)) : ℕ) : ZMod M1) = (((y : ℤ) - o - ((y' : ℤ) - o) : ℤ) : ZMod M1) := fun y y' => by
    rw [sb_cast, v, v]; push_cast; ring
  have dc : ∀ y : ℕ, ((dist y o : ℕ) : ZMod M1) = ((|(y : ℤ) - o| : ℤ) : ZMod M1) := fun y => by rw [← dist_cast]; push_cast; rfl
  have T := gamT_spec (μ := μ) (nv0 := Nat.mul N1 (dist y0 o)) (nv := Nat.mul N1 (Nat.add (dist y1 o) (Nat.add (dist y2 o) (dist y3 o)))) h0 h1 h2 hnn (dv y3 y2) (dv y1 y3) (dv y2 y1)
    (by rw [natMul, Nat.cast_mul, N1_cast, dc]; push_cast; ring)
    (by rw [natMul, Nat.cast_mul, N1_cast, natAdd, natAdd, Nat.cast_add, Nat.cast_add, dc, dc, dc]; push_cast; ring)
  have Sx := gamS_spec (μ := μ) hsg h0 h1 h2 (dv y3 y2) (dv y1 y3) (dv y2 y1) (v y0) hA hB
  have ch : ∀ l : ℕ, ((Nat.mul oneabS2 (Nat.mul l (sb Q P)) : ℕ) : ZMod M1) = P16 fun _ v => 268435456 * (l * (qv v - pv v)) := by
    intro l
    have : ((l : ℕ) : ZMod M1) = ((l : ℤ) : ZMod M1) := by push_cast; rfl
    rw [natMul, natMul, Nat.cast_mul, Nat.cast_mul, sb_cast, hQ, hP, P4_neg, P4_add, oneabS2_PR, this, P4_smul, PR_mul]; congr 1
  interval_cases kind
  · refine ⟨_, _, _, _, μ, h, hμ, ?_, ?_, ?_⟩
    · rw [natAdd, Nat.cast_add, T, ch, P16_add]; rfl
    · rw [natAdd, Nat.cast_add, Sx, ch, P16_add]; rfl
    · rw [Nat.cast_zero]; exact P16_zero
  · refine ⟨_, _, _, _, μ, h, hμ, ?_, ?_, ?_⟩
    · rw [Nat.cast_zero]; exact P16_zero
    · rw [natAdd, Nat.cast_add, T, ch, P16_add]; rfl
    · rw [natAdd, Nat.cast_add, Sx, ch, P16_add]; rfl

/-! ### The leaves -/

theorem rays_spec {kind r0 r1 : ℕ} (hk : kind < 2) (h0 : r0 ≤ 16384) (h1 : r1 ≤ 16384) {k : ℕ → ℕ → ℕ → Bool} (h : rays kind r0 r1 k = true) :
    ∃ t2 tr r2, k t2 tr r2 = true ∧
      (∀ x0 x1 y0 y1 : ℕ, x0 ≤ 16384 → x1 ≤ 16384 → y0 ≤ 16384 → y1 ≤ 16384 → ∀ j < 3, T3 x0 x1 y0 y1 j ≤ 2 ^ 29) ∧
      t2 = T3 (tE kind r0) (tE kind r1) (tE kind r0) (tE kind r1) 0 + T3 (tE kind r0) (tE kind r1) (tE kind r0) (tE kind r1) 1 * R1 + T3 (tE kind r0) (tE kind r1) (tE kind r0) (tE kind r1) 2 * R2 ∧
      tr = T3 (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1) 0 + T3 (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1) 1 * R1 + T3 (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1) 2 * R2 ∧
      r2 = T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1) 0 + T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1) 1 * R1 + T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1) 2 * R2 := by
  have b : ∀ x0 x1 y0 y1 : ℕ, x0 ≤ 16384 → x1 ≤ 16384 → y0 ≤ 16384 → y1 ≤ 16384 → ∀ j < 3, T3 x0 x1 y0 y1 j ≤ 2 ^ 29 := by
    intro x0 x1 y0 y1 a b c d j hj
    have := Nat.mul_le_mul a c; have := Nat.mul_le_mul b d; have := Nat.mul_le_mul a d; have := Nat.mul_le_mul b c
    unfold T3; split <;> omega
  have e1 : TA = 16384 * 16384 + 16384 * 16384 * R1 + (16384 * 16384 + 16384 * 16384) * R2 := by unfold TA SS; ring
  have e2 : RT r0 r1 = 16384 * r0 + 16384 * r1 * R1 + (16384 * r1 + 16384 * r0) * R2 := by
    show S * (r0 + (r1 * R1 + (r0 + r1) * R2)) = _; unfold S; ring
  have e2' : RT r0 r1 = r0 * 16384 + r1 * 16384 * R1 + (r0 * 16384 + r1 * 16384) * R2 := by
    show S * (r0 + (r1 * R1 + (r0 + r1) * R2)) = _; unfold S; ring
  have e3 : RS r0 r1 = r0 * r0 + r1 * r1 * R1 + (r0 * r1 + r1 * r0) * R2 := by
    show r0 * r0 + (r1 * r1 * R1 + 2 * (r0 * r1) * R2) = _; ring
  interval_cases kind
  · refine ⟨_, _, _, h, b, ?_, ?_, ?_⟩ <;> simp only [T3, tE, rE, if_true]
    · exact e1
    · exact e2
    · exact e3
  · refine ⟨_, _, _, h, b, ?_, ?_, ?_⟩ <;> simp only [T3, tE, rE, one_ne_zero, if_false]
    · exact e3
    · exact e2'
    · exact e1

theorem nS_cast (x : ℕ) : ((Nat.add x nS : ℕ) : ZMod M1) = x - 16384 := by
  rw [natAdd, Nat.cast_add]; unfold nS; rw [Nat.cast_mul, N1_cast, S_cast]; ring

theorem ca_bd {a0 a1 : ℕ} (h : a0 ≤ a1) (h1 : a1 ≤ 32768) (c : ℕ) : |ca a0 a1 c| ≤ 16384 := by unfold ca; split <;> (rw [abs_le]; constructor <;> omega)
theorem cb_bd {a0 a1 : ℕ} (h : a0 ≤ a1) (h1 : a1 ≤ 32768) (c : ℕ) : |cb a0 a1 c| ≤ 16384 := by unfold cb; split <;> (rw [abs_le]; constructor <;> omega)

theorem ca_cast (a0 a1 : ℕ) : ((Nat.add (Nat.mul (Nat.add a0 nS) a0c) (Nat.mul (Nat.add a1 nS) a1c) : ℕ) : ZMod M1) = PR (ca a0 a1) := by
  show ((Nat.add a0 nS * a0c + Nat.add a1 nS * a1c : ℕ) : ZMod M1) = _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, nS_cast, nS_cast]
  unfold a1c a0c PR ca; push_cast; rw [X4_cast, X8_cast]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
theorem cb_cast (a0 a1 : ℕ) : ((Nat.add (Nat.mul (Nat.add a0 nS) b0c) (Nat.mul (Nat.add a1 nS) b1c) : ℕ) : ZMod M1) = PR (cb a0 a1) := by
  show ((Nat.add a0 nS * b0c + Nat.add a1 nS * b1c : ℕ) : ZMod M1) = _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, nS_cast, nS_cast]
  unfold b1c b0c PR cb; push_cast; rw [X4_cast, X8_cast]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

theorem leaf_spec {f kind sg n0 n1 n2 a0 a1 b0 b1 r0 r1 p0 p1 q0 q1 D x2 xr y2 : ℕ} {σ : ℤ} {pv qv : ℕ → ℤ} {μ : Mul} (hk : kind < 2) (hσ : |σ| ≤ 1)
    (hsg : (sg : ZMod M1) = (σ : ZMod M1)) (hH : Hull p0 p1 q0 q1 pv qv)
    (h0 : (n0 : ZMod M1) = P4 (nu f pv qv 0)) (h1 : (n1 : ZMod M1) = P4 (nu f pv qv 1)) (h2 : (n2 : ZMod M1) = P4 (nu f pv qv 2))
    (ha : a0 ≤ a1) (ha1 : a1 ≤ 32768) (hb : b0 ≤ b1) (hb1 : b1 ≤ 32768) (hr0 : r0 ≤ 16384) (hr1 : r1 ≤ 16384)
    (hμ : μ.Valid) (hx : Exts kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1) (cb b0 b1) x2 xr y2) {k : ℕ → Bool}
    (h : leaf kind sg n0 n1 n2 a0 a1 b0 b1 r0 r1 D x2 xr y2 k = true) : (∃ D', k D' = true) ∧ LeafOK f kind σ pv qv a0 a1 b0 b1 r0 r1 := by
  have hν : ∀ i, ∀ v < 4, |nu f pv qv i v| ≤ 16384 := fun i => nu_bd hH i
  unfold leaf at h
  obtain ⟨D', C0, C1, C2, γ, h, hγ, bγ⟩ := rdc_spec (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) _ [0, 1, 2, 3, 4, 5, 6] (by decide) _ _ _ _ _ (fun _ _ => 0) 0
    ⟨by unfold P8; simp, by unfold P8; simp, by unfold P8; simp, fun _ => by simp⟩ (fun _ _ => by simp) h
  rw [Bool.and_eq_true] at h
  refine ⟨⟨D', h.2⟩, ?_⟩
  obtain ⟨t2, tr, r2, h, bT, et, er, es⟩ := rays_spec hk hr0 hr1 h.1
  -- the directions
  have bd : ∀ i, ∀ s < 8, ∀ v < 4, |dd (nu f pv qv) γ i s v| ≤ 7 * 2 ^ 30 := by
    intro i s _ v hv
    have g : ∀ i s, |γ i s| ≤ 7 * 2 ^ 15 := fun i s => (bγ i s).trans (by norm_num)
    have : ∀ i j i' j', |nu f pv qv i v * γ j s - nu f pv qv i' v * γ j' s| ≤ 7 * 2 ^ 30 := fun i j i' j' => by
      have a := abs_le.mp (abs_mul_le (hν i v hv) (g j s)); have b := abs_le.mp (abs_mul_le (hν i' v hv) (g j' s))
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    unfold dd; split <;> exact this _ _ _ _
  have bd' : ∀ i, ∀ s < 8, ∀ v < 4, |dd (nu f pv qv) γ i s v| < 2 ^ 34 := fun i s hs v hv => (bd i s hs v hv).trans_lt (by norm_num)
  have e0 : crb n1 C2 n2 C1 = dg (dd (nu f pv qv) γ 0) := crb_spec h1 h2 hγ.c1 hγ.c2 (bd' 0)
  have e1 : crb n2 C0 n0 C2 = dg (dd (nu f pv qv) γ 1) := crb_spec h2 h0 hγ.c2 hγ.c0 (bd' 1)
  have e2 : crb n0 C1 n1 C0 = dg (dd (nu f pv qv) γ 2) := crb_spec h0 h1 hγ.c0 hγ.c1 (bd' 2)
  rw [e0, e1, e2] at h
  unfold leaf2 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hnz, h⟩ := h
  obtain ⟨m, hm, bm, em⟩ := supp_spec (bd' 0) (bd' 1) (bd' 2)
  refine ⟨μ, hμ, γ, hγ.sum, ?_, m, hm, ?_⟩
  · have hks : Nat.mod (Nat.shiftRight D 16) 8 < 8 := Nat.mod_lt _ (by norm_num)
    have : ∀ i, ∃ i' < 3, pick i (dg (dd (nu f pv qv) γ 0)) (dg (dd (nu f pv qv) γ 1)) (dg (dd (nu f pv qv) γ 2)) = dg (dd (nu f pv qv) γ i') := fun i => by
      unfold pick; split
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
    obtain ⟨i', hi', e⟩ := this (Nat.mod (Nat.shiftRight D 14) 4)
    rw [e] at hnz
    exact ⟨i', hi', _, hks, nonz_spec (bd' i') hks hnz⟩
  · have hch : ∀ v < 4, |qv v - pv v| ≤ 32768 := fun v hv => by
      have a := abs_le.mp (hH.bp v hv); have b := abs_le.mp (hH.bq v hv); rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have bx := fun c v (hv : v < 4) => ex_bd (kind := kind) hσ hμ (ν := nu f pv qv) (ch := fun v => qv v - pv v) (fun i => hν i v hv) (hch v hv) (ca_bd ha ha1 c) (cb_bd hb hb1 c)
    have wd : ∀ {x y : ℕ}, y ≤ 32768 → (y - x) * (y - x) ≤ 2 ^ 30 := fun {x y} h => by
      have : y - x ≤ 32768 := by omega
      calc _ ≤ 32768 * 32768 := Nat.mul_le_mul this this
        _ = _ := by norm_num
    have bE : ∀ {r : ℕ}, r ≤ 16384 → tE kind r ≤ 16384 ∧ rE kind r ≤ 16384 := fun h => by unfold tE rE; constructor <;> split <;> omega
    have hA := ca_cast a0 a1; have hB := cb_cast b0 b1
    have wx := fun i l (hl : l < 3) I hI => wext_spec (I := I) (vt l) hI (vt_le l hl) (vt_sum l hl) (bd' i)
    refine forms_spec (T3 (tE kind r0) (tE kind r1) (tE kind r0) (tE kind r1)) (T3 (tE kind r0) (tE kind r1) (rE kind r0) (rE kind r1)) (T3 (rE kind r0) (rE kind r1) (rE kind r0) (rE kind r1))
      et er es (bT _ _ _ _ (bE hr0).1 (bE hr1).1 (bE hr0).1 (bE hr1).1) (bT _ _ _ _ (bE hr0).1 (bE hr1).1 (bE hr0).2 (bE hr1).2) (bT _ _ _ _ (bE hr0).2 (bE hr1).2 (bE hr0).2 (bE hr1).2)
      (wd ha1) (wd hb1) hσ hsg (ww (nu f pv qv) γ) (fun v => ∑ s ∈ Finset.range 8, m s v)
      (wx 0 0 (by norm_num) _ I0_eq) (wx 1 1 (by norm_num) _ I1_eq) (wx 2 2 (by norm_num) _ I2_eq) (wx 0 1 (by norm_num) _ I1_eq) (wx 1 0 (by norm_num) _ I0_eq)
      (wx 0 2 (by norm_num) _ I2_eq) (wx 2 0 (by norm_num) _ I0_eq) (wx 1 2 (by norm_num) _ I2_eq) (wx 2 1 (by norm_num) _ I1_eq) em (ca a0 a1) (cb b0 b1) hA hB ?_ ?_ ?_
      (fun _ v => ex2 kind μ (nu f pv qv) (fun v => qv v - pv v) v) (fun c v => exr kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1 c) (cb b0 b1 c) v)
      (fun c v => exs kind σ μ (nu f pv qv) (fun v => qv v - pv v) (ca a0 a1 c) (cb b0 b1 c) v) hx.h2 hx.hr hx.hs ?_ bm (fun c _ => ca_bd ha ha1 c) (fun c _ => cb_bd hb hb1 c)
      (fun c _ v hv => (bx c v hv).1) (fun c _ v hv => (bx c v hv).2.1) (fun c _ v hv => (bx c v hv).2.2) h
    · rw [natMul, natAdd (Nat.add a0 nS), natAdd (Nat.add b0 nS), Nat.cast_mul, Nat.cast_add, Nat.cast_add, natMul, natMul, Nat.cast_mul, Nat.cast_mul, nS_cast, nS_cast, nS_cast, nS_cast, X4_cast, X8_cast]
      unfold PR ca cb; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
    · rw [natAdd (Nat.mul _ _), Nat.cast_add]; simp only [natMul, Nat.cast_mul, nS_cast]
      unfold a1c a0c PR ca; push_cast; rw [X4_cast, X8_cast]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
    · rw [natAdd (Nat.mul _ _), Nat.cast_add]; simp only [natMul, Nat.cast_mul, nS_cast]
      unfold b1c b0c PR cb; push_cast; rw [X4_cast, X8_cast]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
    · intro i l v hv
      have : ∀ s ∈ Finset.range 8, |dd (nu f pv qv) γ i s v * vt l s| ≤ 7 * 2 ^ 30 * 15 := fun s hs => by
        refine abs_mul_le (bd i s (Finset.mem_range.mp hs) v hv) ?_
        have : vt l s < 16 := Nat.mod_lt _ (by norm_num)
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.le_of_lt_succ this
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ this).trans ?_)
      norm_num

/-- The parameters of a box are in order. -/
structure Dom (p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ) : Prop where
  p : p0 ≤ p1
  p1 : p1 ≤ 32768
  q : q0 ≤ q1
  q1 : q1 ≤ 32768
  a : a0 ≤ a1
  a1 : a1 ≤ 32768
  b : b0 ≤ b1
  b1 : b1 ≤ 32768
  r : r0 ≤ r1
  r1 : r1 ≤ 16384

/-- The sign of a box. -/
def sg (neg : Bool) : ℤ := if neg then -1 else 1

theorem sgn_cast (neg : Bool) : ((sgn neg : ℕ) : ZMod M1) = ((sg neg : ℤ) : ZMod M1) := by
  cases neg
  · simp [sgn, sg]
  · show ((N1 : ℕ) : ZMod M1) = _; rw [N1_cast]; simp [sg]

theorem sg_abs (neg : Bool) : |sg neg| ≤ 1 := by cases neg <;> simp [sg]

theorem sqs_cast {f R : ℕ} (hf : f < 3) {pv qv : ℕ → ℤ} (h : (R : ZMod M1) = P4 fun v => pv v ^ 2 + qv v ^ 2) :
    ((sqs R : ℕ) : ZMod M1) = P4 fun v => 2 * (nu f pv qv 0 v ^ 2 + nu f pv qv 1 v ^ 2 + nu f pv qv 2 v ^ 2) := by
  show ((2 * (SS * one4 + R) : ℕ) : ZMod M1) = _
  simp only [nu_sq hf]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, h, one4_cast]
  unfold P4 SS; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

section
variable {f kind D p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ} {neg : Bool} {k : ℕ → Bool}

theorem leafA_spec (hf : f < 3) (hk : kind < 2) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) (h : leafA f kind neg D k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true) :
    (∃ D', k D' = true) ∧ ∃ pv qv, Hull p0 p1 q0 q1 pv qv ∧ LeafOK f kind (sg neg) pv qv a0 a1 b0 b1 r0 r1 := by
  obtain ⟨pv, qv, P, Q, R, h, hH, hP, hQ, _⟩ := views_spec d.p d.p1 d.q d.q1 h
  obtain ⟨n0, n1, n2, h, h0, h1, h2⟩ := shft_spec hf hP hQ h
  have := leaf_spec (μ := ⟨0, 0, 0, 0, 0, 0, 4096⟩) hk (sg_abs neg) (sgn_cast neg) hH h0 h1 h2 d.a d.a1 d.b d.b1 (d.r.trans d.r1) d.r1 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by simp [ex2, gT, ← P16_zero], by simp [exr, gT, gS, ← P16_zero], by simp [exs, gS, ← P16_zero]⟩ h
  exact ⟨this.1, pv, qv, hH, this.2⟩

theorem leafB_spec (hf : f < 3) (hk : kind < 2) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) (h : leafB f kind neg D k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true) :
    (∃ D', k D' = true) ∧ ∃ pv qv, Hull p0 p1 q0 q1 pv qv ∧ LeafOK f kind (sg neg) pv qv a0 a1 b0 b1 r0 r1 := by
  obtain ⟨pv, qv, P, Q, R, h, hH, hP, hQ, hR⟩ := views_spec d.p d.p1 d.q d.q1 h
  obtain ⟨n0, n1, n2, h, h0, h1, h2⟩ := shft_spec hf hP hQ h
  obtain ⟨D', x2, xr, y2, μ, h, hμ, hx⟩ := mults_spec hk (sgn_cast neg) h0 h1 h2 (sqs_cast hf hR) hP hQ (ca_cast a0 a1) (cb_cast b0 b1) h
  have := leaf_spec hk (sg_abs neg) (sgn_cast neg) hH h0 h1 h2 d.a d.a1 d.b d.b1 (d.r.trans d.r1) d.r1 hμ hx h
  exact ⟨this.1, pv, qv, hH, this.2⟩

theorem leafC_spec (hf : f < 3) (hk : kind < 2) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) (h : leafC f kind neg D k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true) :
    (∃ D', k D' = true) ∧ ∃ pv qv, Hull p0 p1 q0 q1 pv qv ∧ OutOK f kind (sg neg) pv qv a0 a1 b0 b1 r0 r1 := by
  obtain ⟨pv, qv, P, Q, R, h, hH, hP, hQ, hR⟩ := views_spec d.p d.p1 d.q d.q1 h
  obtain ⟨n0, n1, n2, h, h0, h1, h2⟩ := shft_spec hf hP hQ h
  obtain ⟨D', x2, xr, y2, μ, h, hμ, hx⟩ := mults_spec hk (sgn_cast neg) h0 h1 h2 (sqs_cast hf hR) hP hQ (ca_cast a0 a1) (cb_cast b0 b1) h
  rw [Bool.and_eq_true] at h
  refine ⟨⟨D', h.2⟩, pv, qv, hH, μ, hμ, ?_⟩
  obtain ⟨t2, tr, r2, h, bT, et, er, es⟩ := rays_spec hk (d.r.trans d.r1) d.r1 h.1
  have hν : ∀ i, ∀ v < 4, |nu f pv qv i v| ≤ 16384 := fun i => nu_bd hH i
  have hch : ∀ v < 4, |qv v - pv v| ≤ 32768 := fun v hv => by
    have a := abs_le.mp (hH.bp v hv); have b := abs_le.mp (hH.bq v hv); rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have bx := fun c v (hv : v < 4) => ex_bd (kind := kind) (sg_abs neg) hμ (ν := nu f pv qv) (ch := fun v => qv v - pv v) (fun i => hν i v hv) (hch v hv) (ca_bd d.a d.a1 c) (cb_bd d.b d.b1 c)
  have l : ∀ {x : ℤ}, |x| ≤ 2 ^ 76 → |x| < 2 ^ 78 := fun h => h.trans_lt (by norm_num)
  have bE : ∀ {r : ℕ}, r ≤ 16384 → tE kind r ≤ 16384 ∧ rE kind r ≤ 16384 := fun h => by unfold tE rE; constructor <;> split <;> omega
  have hr0 := bE (d.r.trans d.r1); have hr1 := bE d.r1
  have hz : Be16 = pk 112 16 (fun i => ((fun _ => (0 : ℤ)) i + (2 ^ 78 : ℕ)).toNat) := by
    unfold Be16 one16 one4 oneab X1 X2 X3 X4 X8 L; decide +kernel
  have hT : TOP1 + 1 * ones = TOP := by
    unfold TOP1; rw [one_mul]; refine Nat.sub_add_cancel ?_
    unfold TOP; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have := last_spec (m := 1) le_rfl hT _ _ _ et er es _ _ _ (fun _ => 0) (fun _ => 0) (bi_spec hx.h2 fun c _ v hv => l (bx c v hv).1) (bi_spec hx.hr fun c _ v hv => l (bx c v hv).2.1)
    (bi_spec hx.hs fun c _ v hv => l (bx c v hv).2.2) hz hz (fun i _ => (l (bx (i / 4) (i % 4) (by omega)).1).le) (fun i _ => (l (bx (i / 4) (i % 4) (by omega)).2.1).le)
    (fun i _ => (l (bx (i / 4) (i % 4) (by omega)).2.2).le) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (bT _ _ _ _ hr0.1 hr1.1 hr0.1 hr1.1) (bT _ _ _ _ hr0.1 hr1.1 hr0.2 hr1.2) (bT _ _ _ _ hr0.2 hr1.2 hr0.2 hr1.2) (by norm_num) (by norm_num) h
  intro j hj c hc v hv
  have := this 0 (by norm_num) j hj (4 * c + v) (by omega)
  unfold lastVal at this
  dsimp only at this
  rw [show (4 * c + v) / 4 = c by omega, show (4 * c + v) % 4 = v by omega] at this
  push_cast at this ⊢
  linarith
end

end CompactSeptopert.Kernel

end
