module

public import Compact.Symmetry

@[expose] public section

/-!
# Regions, boxes and covers

`Covered` is what a certificate proves about the poses of a box: a pose of the domain that fits, also with contact, is the identity or in one of the regions.

The tree of boxes doesn't treat all poses near the identity. A `Region` is a set of poses with view `(1, p, q)` and a rotation with quaternion `(1, w)`; it is left to another
proof. Most regions are the product of a set of views and a set of rotations.
-/

namespace Compact

/-- Linear inequalities for the view, for the rotation, and for both together. -/
structure Region where
  /-- `(A, B, C)` stands for `0 ≤ A + B p + C q`. -/
  view : List (ℤ × ℤ × ℤ)
  /-- `(A₀, A₁, A₂, B)` stands for `|A₀ w₀ + A₁ w₁ + A₂ w₂| ≤ B`. -/
  rot : List (ℤ × ℤ × ℤ × ℤ)
  /-- `((A, B, C), (D₀, D₁, D₂))` stands for `0 ≤ A + B p + C q + D₀ w₀ + D₁ w₁ + D₂ w₂`. -/
  mixed : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))

/-- All views, and the rotations with `|w i| ≤ 1 / k`. -/
def Region.cube (k : ℕ) : Region := ⟨[], [(k, 0, 0, 1), (0, k, 0, 1), (0, 0, k, 1)], []⟩

/-- All views, and the rotations with `|w 0| ≤ 1 / a`, `|w 1| ≤ 1 / b` and `|w 2| ≤ 1 / c`. -/
def Region.cuboid (a b c : ℕ) : Region := ⟨[], [(a, 0, 0, 1), (0, b, 0, 1), (0, 0, c, 1)], []⟩

/-- The pose with view `(1, p, q)` and quaternion `(1, w)` is in the region. -/
def InRegion (R : Region) (p q : ℝ) (w : Fin 3 → ℝ) : Prop :=
  (∀ x ∈ R.view, 0 ≤ (x.1 : ℝ) + x.2.1 * p + x.2.2 * q) ∧ (∀ x ∈ R.rot, |(x.1 : ℝ) * w 0 + x.2.1 * w 1 + x.2.2.1 * w 2| ≤ x.2.2.2) ∧
    ∀ x ∈ R.mixed, 0 ≤ (x.1.1 : ℝ) + x.1.2.1 * p + x.1.2.2 * q + x.2.1 * w 0 + x.2.2.1 * w 1 + x.2.2.2 * w 2

/-- The rotations of the region have quaternions `(1, w)` with `|w| ≤ 1 / R`. -/
def Region.InBall (A : Region) (R : ℕ) : Prop := ∀ (p q : ℝ) (w : Fin 3 → ℝ), InRegion A p q w → (R : ℝ) ^ 2 * (w ⬝ᵥ w) ≤ 1

theorem Region.cuboid_inBall {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : R ^ 2 * ((b * c) ^ 2 + (a * c) ^ 2 + (a * b) ^ 2) ≤ (a * b * c) ^ 2) :
    (Region.cuboid a b c).InBall R := by
  rintro p q w ⟨-, h1, -⟩
  simp only [Region.cuboid, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1
  obtain ⟨h0, h1, h2⟩ := h1
  simp only [Int.cast_natCast, Int.cast_zero, Int.cast_one, zero_mul, add_zero, zero_add] at h0 h1 h2
  have ha : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : (0 : ℝ) < c := by exact_mod_cast hc
  have h : (R : ℝ) ^ 2 * ((b * c) ^ 2 + (a * c) ^ 2 + (a * b) ^ 2) ≤ (a * b * c) ^ 2 := by exact_mod_cast h
  have sq : ∀ {x : ℝ}, |x| ≤ 1 → x ^ 2 ≤ 1 := fun h => (sq_le_one_iff_abs_le_one _).mpr h
  have e : ((a : ℝ) * b * c) ^ 2 * (w ⬝ᵥ w) = (b * c) ^ 2 * (a * w 0) ^ 2 + (a * c) ^ 2 * (b * w 1) ^ 2 + (a * b) ^ 2 * (c * w 2) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  have s : ((a : ℝ) * b * c) ^ 2 * (w ⬝ᵥ w) ≤ (b * c) ^ 2 + (a * c) ^ 2 + (a * b) ^ 2 := by
    rw [e]
    have g := fun {x : ℝ} (h : |x| ≤ 1) (y : ℝ) => mul_le_mul_of_nonneg_left (sq h) (sq_nonneg y)
    linarith [g h0 (b * c), g h1 (a * c), g h2 (a * b)]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((a : ℝ) * b * c) ^ 2)
  linarith [mul_le_mul_of_nonneg_left s (sq_nonneg (R : ℝ))]

/-- The rotation is the identity, or the pose is in one of the regions. -/
def Handled (T : List Region) (p q q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := u = 0 ∨ q₀ = 1 ∧ ∃ R ∈ T, InRegion R p q u

/-- In the region, the identity is the only fit, also with contact, as far as the pose is in the domain for the symmetry. -/
def RegionOK {J : Type*} (V : J → Fin 3 → ℝ) (R : Region) (S : Symmetry := .s3) : Prop :=
  ∀ (p q : ℝ) (w : Fin 3 → ℝ), S.View p q → Cell S.rad S.walls ![1, p, q] 1 w → InRegion R p q w → Good V ![1, p, q] 1 w

/-! ### Boxes and covers -/

/-- A box: five intervals. The numbers are the coordinates plus 1, times `2 ^ 14`. -/
structure Box where
  (p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : Nat)

/-- The box for a whole chart. -/
def root : Box := ⟨0, 32768, 0, 32768, 0, 32768, 0, 32768, 0, 32768⟩

/-- The box for a whole chart: the views have `S.low ≤ p` and `S.low ≤ q`. -/
def Symmetry.root (S : Symmetry) : Box :=
  { p0 := 16384 * (S.low + 1).toNat, p1 := 32768, q0 := 16384 * (S.low + 1).toNat, q1 := 32768, x0 := 0, x1 := 32768, y0 := 0, y1 := 32768, z0 := 0, z1 := 32768 }

/-- The point `(p, q, x, y, z)` is in the box. The upper end for `p` belongs to the box only at the end of the domain. -/
structure InBox (b : Box) (p q x y z : ℝ) : Prop where
  p0 : (b.p0 : ℝ) ≤ 16384 * (p + 1)
  p1 : 16384 * (p + 1) < b.p1 ∨ b.p1 = 32768 ∧ 16384 * (p + 1) ≤ b.p1
  q0 : (b.q0 : ℝ) ≤ 16384 * (q + 1)
  q1 : 16384 * (q + 1) ≤ b.q1
  x0 : (b.x0 : ℝ) ≤ 16384 * (x + 1)
  x1 : 16384 * (x + 1) ≤ b.x1
  y0 : (b.y0 : ℝ) ≤ 16384 * (y + 1)
  y1 : 16384 * (y + 1) ≤ b.y1
  z0 : (b.z0 : ℝ) ≤ 16384 * (z + 1)
  z1 : 16384 * (z + 1) ≤ b.z1

theorem InBox.p1' {b : Box} {p q x y z : ℝ} (h : InBox b p q x y z) : 16384 * (p + 1) ≤ b.p1 := by
  rcases h.p1 with h | h
  exacts [h.le, h.2]

theorem inBox_root {p q x y z : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : InBox root p q x y z := by
  have hp := abs_le.mp hp; have hq := abs_le.mp hq; have hx := abs_le.mp hx; have hy := abs_le.mp hy; have hz := abs_le.mp hz
  unfold root
  constructor <;> push_cast <;> first | linarith | exact Or.inr ⟨trivial, by linarith⟩

/-- **The claim for a box** in chart `c`, with the regions `T`. -/
def Covered {J : Type*} (V : J → Fin 3 → ℝ) (S : Symmetry) (T : List Region) (c : ℕ) (b : Box) : Prop :=
  ∀ p q x y z : ℝ, InBox b p q x y z → InDomain S p q (tq c 1 x y z) (uv c 1 x y z) → Fits V ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) →
    Handled T p q (tq c 1 x y z) (uv c 1 x y z)

/-- The order of the vertices doesn't matter. -/
theorem Covered.congr {J J' : Type*} {V : J → Fin 3 → ℝ} {V' : J' → Fin 3 → ℝ} {S : Symmetry} {T : List Region} {c : ℕ} {b : Box} (e : J ≃ J') (he : ∀ j, V' (e j) = V j)
    (h : Covered V' S T c b) : Covered V S T c b := fun p q x y z hb hd ⟨τ, hf⟩ => h p q x y z hb hd ⟨τ, fun d hd hd0 i' => by
  obtain ⟨j, hj⟩ := hf d hd hd0 (e.symm i')
  exact ⟨e j, by rwa [he, ← e.apply_symm_apply i', he]⟩⟩

end Compact

end
