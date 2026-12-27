module

public import Compact.Arith
public import Compact.Defs

@[expose] public section

/-!
# The arithmetic of the checker: the values of the form

The quaternion `(t, u)` is in one of four charts: in chart 0 `t` is `den`, in chart `i + 1` it is `u i`; the other three coordinates are `x`, `y`, `z`, and in chart
`i + 1` the coordinate at the place `i` is `t` (`tq`, `uq`). `test2_spec`: if the test succeeds, the form (`Fz`) with the contribution of the multipliers is at least 0
at each corner of the box for each corner view, and the square coefficients of the coordinates of `u` that vary in
the chart aren't positive.
-/

set_option linter.concreteInstances false -- `[Lane]` is a parameter without a type

namespace Compact.Kernel

theorem abs_mul_le {x y X Y : ℤ} (h1 : |x| ≤ X) (h2 : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem dist_cast (x o : ℕ) : ((dist x o : ℕ) : ℤ) = |(x : ℤ) - o| := by
  show (((x - o) + (o - x) : ℕ) : ℤ) = _
  rcases le_total x o with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

variable [Lane]

set_option exponentiation.threshold 100000

theorem sb_cast (x y : ℕ) : ((sb x y : ℕ) : ZMod M1) = x + (-1) * y := by
  show ((x + N1 * y : ℕ) : ZMod M1) = _
  rw [Nat.cast_add, Nat.cast_mul, N1_cast]

theorem P4_neg (f : ℕ → ℤ) : (-1) * P4 f = P4 fun v => -f v := by
  have := P4_smul (-1) f; push_cast at this; rw [this]; congr 1; funext v; ring
theorem P32_two (f : ℕ → ℕ → ℤ) : 2 * P32 f = P32 fun j v => 2 * f j v := by
  have := P32_smul 2 f; push_cast at this; exact this
theorem P32_den2 (f : ℕ → ℕ → ℤ) : ((den2 : ℕ) : ZMod M1) * P32 f = P32 fun j v => 32768 * f j v := by
  have := P32_smul 32768 f; push_cast at this; unfold den2; push_cast; exact this
theorem den_cast : ((den : ℕ) : ZMod M1) = 16384 := by unfold den; norm_num
theorem negDen_cast (x : ℕ) : ((Nat.add x negDen : ℕ) : ZMod M1) = ((x - 16384 : ℤ) : ZMod M1) := by
  rw [natAdd, Nat.cast_add]; unfold negDen; rw [Nat.cast_mul, N1_cast, den_cast]; push_cast; ring

/-! ### The charts -/

/-- The coordinates at the corner `r`. -/
def cx (x0 x1 r : ℕ) : ℤ := if r % 2 = 0 then (x0 : ℤ) - 16384 else (x1 : ℤ) - 16384
def cy (y0 y1 r : ℕ) : ℤ := if r / 2 % 2 = 0 then (y0 : ℤ) - 16384 else (y1 : ℤ) - 16384
def cz (z0 z1 r : ℕ) : ℤ := if r / 4 % 2 = 0 then (z0 : ℤ) - 16384 else (z1 : ℤ) - 16384

/-- `t` and `u` at the corner `r` of the box. -/
def tC (c : ℕ) (b : Box) (r : ℕ) : ℤ := tq c 16384 (cx b.x0 b.x1 r) (cy b.y0 b.y1 r) (cz b.z0 b.z1 r)
def uC (c : ℕ) (b : Box) (i r : ℕ) : ℤ := uq c 16384 (cx b.x0 b.x1 r) (cy b.y0 b.y1 r) (cz b.z0 b.z1 r) i

theorem lx_cast {a b : ℕ} {α β : ℤ} (ha : (a : ZMod M1) = (α : ZMod M1)) (hb : (b : ZMod M1) = (β : ZMod M1)) :
    ((lx a b : ℕ) : ZMod M1) = P8 fun r => if r % 2 = 0 then α else β := by
  show (((a + b * X4) * ((1 + X8) * (1 + R1)) : ℕ) : ZMod M1) = _
  push_cast; rw [ha, hb, X4_cast, X8_cast, R1_cast]; unfold P8; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
theorem ly_cast {a b : ℕ} {α β : ℤ} (ha : (a : ZMod M1) = (α : ZMod M1)) (hb : (b : ZMod M1) = (β : ZMod M1)) :
    ((ly a b : ℕ) : ZMod M1) = P8 fun r => if r / 2 % 2 = 0 then α else β := by
  show (((a + b * X8) * ((1 + X4) * (1 + R1)) : ℕ) : ZMod M1) = _
  push_cast; rw [ha, hb, X4_cast, X8_cast, R1_cast]; unfold P8; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
theorem lz_cast {a b : ℕ} {α β : ℤ} (ha : (a : ZMod M1) = (α : ZMod M1)) (hb : (b : ZMod M1) = (β : ZMod M1)) :
    ((lz a b : ℕ) : ZMod M1) = P8 fun r => if r / 4 % 2 = 0 then α else β := by
  show (((a + b * R1) * oneab : ℕ) : ZMod M1) = _
  push_cast; rw [ha, hb, oneab_cast, R1_cast]; unfold P8; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

theorem const_cast (n : ℕ) : ((Nat.mul n one8 : ℕ) : ZMod M1) = P8 fun _ => n := by
  rw [natMul, Nat.cast_mul, one8_cast]; unfold P8; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- The intervals of the box are in order. -/
structure _root_.Compact.Box.Ordered (b : Box) : Prop where
  p : b.p0 ≤ b.p1
  p1 : b.p1 ≤ 32768
  q : b.q0 ≤ b.q1
  q1 : b.q1 ≤ 32768
  x : b.x0 ≤ b.x1
  x1 : b.x1 ≤ 32768
  y : b.y0 ≤ b.y1
  y1 : b.y1 ≤ 32768
  z : b.z0 ≤ b.z1
  z1 : b.z1 ≤ 32768

section
variable {c : ℕ} {b : Box}

/-- The products of the coordinates. -/
structure Prods (t : ℕ → ℤ) (u : ℕ → ℕ → ℤ) (tt t0 t1 t2 a00 a01 a02 a11 a12 a22 : ℕ) : Prop where
  tt : (tt : ZMod M1) = P8 fun r => t r * t r
  t0 : (t0 : ZMod M1) = P8 fun r => t r * u 0 r
  t1 : (t1 : ZMod M1) = P8 fun r => t r * u 1 r
  t2 : (t2 : ZMod M1) = P8 fun r => t r * u 2 r
  a00 : (a00 : ZMod M1) = P8 fun r => u 0 r * u 0 r
  a01 : (a01 : ZMod M1) = P8 fun r => u 0 r * u 1 r
  a02 : (a02 : ZMod M1) = P8 fun r => u 0 r * u 2 r
  a11 : (a11 : ZMod M1) = P8 fun r => u 1 r * u 1 r
  a12 : (a12 : ZMod M1) = P8 fun r => u 1 r * u 2 r
  a22 : (a22 : ZMod M1) = P8 fun r => u 2 r * u 2 r

theorem prods_spec (hc : c < 4) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : prods c (Nat.add b.x0 negDen) (Nat.add b.x1 negDen) (Nat.add b.y0 negDen) (Nat.add b.y1 negDen) (Nat.add b.z0 negDen) (Nat.add b.z1 negDen) k = true) :
    ∃ tt t0 t1 t2 a00 a01 a02 a11 a12 a22, k tt t0 t1 t2 a00 a01 a02 a11 a12 a22 = true ∧
      Prods (tC c b) (uC c b) tt t0 t1 t2 a00 a01 a02 a11 a12 a22 := by
  have ee : ((Nat.mul denSq one8 : ℕ) : ZMod M1) = P8 fun _ => 16384 * 16384 := by rw [const_cast]; unfold denSq; norm_num
  have sm : ∀ {x : ℕ} {f : ℕ → ℤ}, (x : ZMod M1) = P8 f → ((Nat.mul den x : ℕ) : ZMod M1) = P8 fun r => 16384 * f r := fun h => by
    rw [natMul, Nat.cast_mul, den_cast, h, ← P8_smul]; push_cast; rfl
  have ex := sm (lx_cast (negDen_cast b.x0) (negDen_cast b.x1))
  have ey := sm (ly_cast (negDen_cast b.y0) (negDen_cast b.y1))
  have ez := sm (lz_cast (negDen_cast b.z0) (negDen_cast b.z1))
  have sq : ∀ x : ℕ, ((Nat.mul (Nat.add x negDen) (Nat.add x negDen) : ℕ) : ZMod M1) = ((((x : ℤ) - 16384) * ((x : ℤ) - 16384) : ℤ) : ZMod M1) := fun x => by
    rw [natMul, Nat.cast_mul, negDen_cast, Int.cast_mul]
  have xx : ((lx (Nat.mul (Nat.add b.x0 negDen) (Nat.add b.x0 negDen)) (Nat.mul (Nat.add b.x1 negDen) (Nat.add b.x1 negDen)) : ℕ) : ZMod M1) =
      P8 fun r => cx b.x0 b.x1 r * cx b.x0 b.x1 r := by
    rw [lx_cast (sq b.x0) (sq b.x1)]; congr 1; funext r; unfold cx; split <;> rfl
  have yy : ((ly (Nat.mul (Nat.add b.y0 negDen) (Nat.add b.y0 negDen)) (Nat.mul (Nat.add b.y1 negDen) (Nat.add b.y1 negDen)) : ℕ) : ZMod M1) =
      P8 fun r => cy b.y0 b.y1 r * cy b.y0 b.y1 r := by
    rw [ly_cast (sq b.y0) (sq b.y1)]; congr 1; funext r; unfold cy; split <;> rfl
  have zz : ((lz (Nat.mul (Nat.add b.z0 negDen) (Nat.add b.z0 negDen)) (Nat.mul (Nat.add b.z1 negDen) (Nat.add b.z1 negDen)) : ℕ) : ZMod M1) =
      P8 fun r => cz b.z0 b.z1 r * cz b.z0 b.z1 r := by
    rw [lz_cast (sq b.z0) (sq b.z1)]; congr 1; funext r; unfold cz; split <;> rfl
  have xy : ((Nat.mul (Nat.mul (Nat.add (Nat.add b.x0 negDen) (Nat.mul (Nat.add b.x1 negDen) X4))
      (Nat.add (Nat.add b.y0 negDen) (Nat.mul (Nat.add b.y1 negDen) X8))) (1 + R1) : ℕ) : ZMod M1) =
      P8 fun r => cx b.x0 b.x1 r * cy b.y0 b.y1 r := by
    rw [natMul, natMul, natAdd (Nat.add b.x0 negDen), natAdd (Nat.add b.y0 negDen), natMul, natMul]
    push_cast; rw [negDen_cast, negDen_cast, negDen_cast, negDen_cast, X4_cast, X8_cast, R1_cast]
    unfold P8 cx cy; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  have xz : ((Nat.mul (Nat.mul (Nat.add (Nat.add b.x0 negDen) (Nat.mul (Nat.add b.x1 negDen) X4))
      (Nat.add (Nat.add b.z0 negDen) (Nat.mul (Nat.add b.z1 negDen) R1))) (1 + X8) : ℕ) : ZMod M1) =
      P8 fun r => cx b.x0 b.x1 r * cz b.z0 b.z1 r := by
    rw [natMul, natMul, natAdd (Nat.add b.x0 negDen), natAdd (Nat.add b.z0 negDen), natMul, natMul]
    push_cast; rw [negDen_cast, negDen_cast, negDen_cast, negDen_cast, X4_cast, X8_cast, R1_cast]
    unfold P8 cx cz; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  have yz : ((Nat.mul (Nat.mul (Nat.add (Nat.add b.y0 negDen) (Nat.mul (Nat.add b.y1 negDen) X8))
      (Nat.add (Nat.add b.z0 negDen) (Nat.mul (Nat.add b.z1 negDen) R1))) (1 + X4) : ℕ) : ZMod M1) =
      P8 fun r => cy b.y0 b.y1 r * cz b.z0 b.z1 r := by
    rw [natMul, natMul, natAdd (Nat.add b.y0 negDen), natAdd (Nat.add b.z0 negDen), natMul, natMul]
    push_cast; rw [negDen_cast, negDen_cast, negDen_cast, negDen_cast, X4_cast, X8_cast, R1_cast]
    unfold P8 cy cz; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  have cm : ∀ {x : ℕ} {f g : ℕ → ℤ}, (x : ZMod M1) = P8 (fun r => f r * g r) → (x : ZMod M1) = P8 fun r => g r * f r := fun h => by
    rw [h]; congr 1; funext r; exact mul_comm _ _
  unfold prods prods1 at h
  interval_cases c
  · exact ⟨_, _, _, _, _, _, _, _, _, _, h, ee, ex, ey, ez, xx, xy, xz, yy, yz, zz⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, h, xx, cm (f := fun _ => 16384) ex, xy, xz, ee, ey, ez, yy, yz, zz⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, h, yy, cm xy, cm (f := fun _ => 16384) ey, yz, xx, cm (f := fun _ => 16384) ex, xz, ee, ez, zz⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, h, zz, cm xz, cm yz, cm (f := fun _ => 16384) ez, xx, xy, cm (f := fun _ => 16384) ex, yy, cm (f := fun _ => 16384) ey, ee⟩

theorem lins_spec (hc : c < 4) {k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (h : lins c b.x0 b.x1 b.y0 b.y1 b.z0 b.z1 k = true) :
    ∃ T U0 U1 U2 AT, k T U0 U1 U2 AT = true ∧ (T : ZMod M1) = P8 (tC c b) ∧ (U0 : ZMod M1) = P8 (uC c b 0) ∧
      (U1 : ZMod M1) = P8 (uC c b 1) ∧ (U2 : ZMod M1) = P8 (uC c b 2) ∧ (AT : ZMod M1) = P8 fun r => |tC c b r| := by
  have e : ((Nat.mul den one8 : ℕ) : ZMod M1) = P8 fun _ => 16384 := by rw [const_cast]; unfold den; norm_num
  have x : ((lx (Nat.add b.x0 negDen) (Nat.add b.x1 negDen) : ℕ) : ZMod M1) = P8 (cx b.x0 b.x1) := lx_cast (negDen_cast b.x0) (negDen_cast b.x1)
  have y : ((ly (Nat.add b.y0 negDen) (Nat.add b.y1 negDen) : ℕ) : ZMod M1) = P8 (cy b.y0 b.y1) := ly_cast (negDen_cast b.y0) (negDen_cast b.y1)
  have z : ((lz (Nat.add b.z0 negDen) (Nat.add b.z1 negDen) : ℕ) : ZMod M1) = P8 (cz b.z0 b.z1) := lz_cast (negDen_cast b.z0) (negDen_cast b.z1)
  have d : ∀ x : ℕ, ((dist x den : ℕ) : ZMod M1) = ((|(x : ℤ) - 16384| : ℤ) : ZMod M1) := fun x => by
    have := dist_cast x den; rw [show ((den : ℕ) : ℤ) = 16384 from rfl] at this; rw [← this]; push_cast; rfl
  unfold lins at h
  interval_cases c
  · exact ⟨_, _, _, _, _, h, e, x, y, z, e⟩
  · refine ⟨_, _, _, _, _, h, x, e, y, z, ?_⟩
    rw [lx_cast (d b.x0) (d b.x1)]; congr 1; funext r; show _ = |cx b.x0 b.x1 r|; unfold cx; split <;> rfl
  · refine ⟨_, _, _, _, _, h, y, x, e, z, ?_⟩
    rw [ly_cast (d b.y0) (d b.y1)]; congr 1; funext r; show _ = |cy b.y0 b.y1 r|; unfold cy; split <;> rfl
  · refine ⟨_, _, _, _, _, h, z, x, y, e, ?_⟩
    rw [lz_cast (d b.z0) (d b.z1)]; congr 1; funext r; show _ = |cz b.z0 b.z1 r|; unfold cz; split <;> rfl

omit [Lane] in
theorem cC_bd (o : b.Ordered) (r : ℕ) : |tC c b r| ≤ 16384 ∧ ∀ i, |uC c b i r| ≤ 16384 := by
  have h : ∀ {a a' : ℕ} (P : Prop) [Decidable P], a ≤ a' → a' ≤ 32768 → |if P then (a : ℤ) - 16384 else (a' : ℤ) - 16384| ≤ 16384 := fun P _ h h' => by
    split <;> rw [abs_le] <;> constructor <;> omega
  have hX : |cx b.x0 b.x1 r| ≤ 16384 := h _ o.x o.x1
  have hY : |cy b.y0 b.y1 r| ≤ 16384 := h _ o.y o.y1
  have hZ : |cz b.z0 b.z1 r| ≤ 16384 := h _ o.z o.z1
  have hE : |(16384 : ℤ)| ≤ 16384 := by norm_num
  refine ⟨?_, fun i => ?_⟩
  · unfold tC tq; split <;> assumption
  · unfold uC uq; split <;> split <;> assumption
end

/-! ### The form -/

/-- The form at the corner view `v`, lowered by `|u|²`. `w` is the matrix of the witness, `h` the outer side. -/
def Fz (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ) (t u0 u1 u2 : ℤ) (v : ℕ) : ℤ :=
  t * t * (w 0 0 v + (w 1 1 v + w 2 2 v) + -h v) + (u0 * u0 * (w 0 0 v + -(w 1 1 v + w 2 2 v) + (-h v + -1)) +
    (u1 * u1 * (w 1 1 v + -(w 0 0 v + w 2 2 v) + (-h v + -1)) + u2 * u2 * (w 2 2 v + -(w 0 0 v + w 1 1 v) + (-h v + -1)))) +
  2 * (t * u0 * (w 2 1 v + -w 1 2 v) + (t * u1 * (w 0 2 v + -w 2 0 v) + t * u2 * (w 1 0 v + -w 0 1 v)) +
    (u0 * u1 * (w 0 1 v + w 1 0 v) + (u0 * u2 * (w 0 2 v + w 2 0 v) + u1 * u2 * (w 1 2 v + w 2 1 v))))

omit [Lane] in
theorem Fz_bd {w : ℕ → ℕ → ℕ → ℤ} {h : ℕ → ℤ} {M t u0 u1 u2 : ℤ} {v : ℕ} (hM : 1 ≤ M) (hw : ∀ i l, |w i l v| ≤ 2 ^ 37 * M) (hh : |h v| ≤ 2 ^ 42 * M)
    (bt : |t| ≤ 16384) (b0 : |u0| ≤ 16384) (b1 : |u1| ≤ 16384) (b2 : |u2| ≤ 16384) : |Fz w h t u0 u1 u2 v| ≤ 2 ^ 75 * M := by
  have q := abs_le.mp hh
  have w' := fun i l => abs_le.mp (hw i l)
  have two : ∀ {g : ℤ} {a b : ℤ}, |a| ≤ 16384 → |b| ≤ 16384 → |g| ≤ 2 ^ 43 * M → |a * b * g| ≤ 16384 * 16384 * (2 ^ 43 * M) := fun ha hb hg => abs_mul_le (abs_mul_le ha hb) hg
  have e0 := abs_le.mp (two bt bt (show |w 0 0 v + (w 1 1 v + w 2 2 v) + -h v| ≤ 2 ^ 43 * M by
    rw [abs_le]; constructor <;> linarith [(w' 0 0).1, (w' 0 0).2, (w' 1 1).1, (w' 1 1).2, (w' 2 2).1, (w' 2 2).2]))
  have e1 := abs_le.mp (two b0 b0 (show |w 0 0 v + -(w 1 1 v + w 2 2 v) + (-h v + -1)| ≤ 2 ^ 43 * M by
    rw [abs_le]; constructor <;> linarith [(w' 0 0).1, (w' 0 0).2, (w' 1 1).1, (w' 1 1).2, (w' 2 2).1, (w' 2 2).2]))
  have e2 := abs_le.mp (two b1 b1 (show |w 1 1 v + -(w 0 0 v + w 2 2 v) + (-h v + -1)| ≤ 2 ^ 43 * M by
    rw [abs_le]; constructor <;> linarith [(w' 0 0).1, (w' 0 0).2, (w' 1 1).1, (w' 1 1).2, (w' 2 2).1, (w' 2 2).2]))
  have e3 := abs_le.mp (two b2 b2 (show |w 2 2 v + -(w 0 0 v + w 1 1 v) + (-h v + -1)| ≤ 2 ^ 43 * M by
    rw [abs_le]; constructor <;> linarith [(w' 0 0).1, (w' 0 0).2, (w' 1 1).1, (w' 1 1).2, (w' 2 2).1, (w' 2 2).2]))
  have m : ∀ i l i' l', |w i l v + -w i' l' v| ≤ 2 ^ 43 * M := fun i l i' l' => by rw [abs_le]; constructor <;> linarith [(w' i l).1, (w' i l).2, (w' i' l').1, (w' i' l').2]
  have p : ∀ i l i' l', |w i l v + w i' l' v| ≤ 2 ^ 43 * M := fun i l i' l' => by rw [abs_le]; constructor <;> linarith [(w' i l).1, (w' i l).2, (w' i' l').1, (w' i' l').2]
  have e4 := abs_le.mp (two bt b0 (m 2 1 1 2)); have e5 := abs_le.mp (two bt b1 (m 0 2 2 0)); have e6 := abs_le.mp (two bt b2 (m 1 0 0 1))
  have e7 := abs_le.mp (two b0 b1 (p 0 1 1 0)); have e8 := abs_le.mp (two b0 b2 (p 0 2 2 0)); have e9 := abs_le.mp (two b1 b2 (p 1 2 2 1))
  unfold Fz
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2, e7.1, e7.2, e8.1, e8.2, e9.1, e9.2]

theorem test2_spec {c ex W00 W11 W22 W01 W10 W02 W20 W12 W21 nh : ℕ} {b : Box} (hc : c < 4) (o : b.Ordered) (w : ℕ → ℕ → ℕ → ℤ) (h : ℕ → ℤ)
    (h00 : (W00 : ZMod M1) = P4 (w 0 0)) (h11 : (W11 : ZMod M1) = P4 (w 1 1)) (h22 : (W22 : ZMod M1) = P4 (w 2 2))
    (h01 : (W01 : ZMod M1) = P4 (w 0 1)) (h10 : (W10 : ZMod M1) = P4 (w 1 0)) (h02 : (W02 : ZMod M1) = P4 (w 0 2))
    (h20 : (W20 : ZMod M1) = P4 (w 2 0)) (h12 : (W12 : ZMod M1) = P4 (w 1 2)) (h21 : (W21 : ZMod M1) = P4 (w 2 1))
    (hnh : (nh : ZMod M1) = P4 fun v => -h v) (e : ℕ → ℕ → ℤ) (he : (ex : ZMod M1) = P32 e)
    {M E : ℤ} (hM : 1 ≤ M)
    (bw : ∀ i l, ∀ v < 4, |w i l v| ≤ 2 ^ 37 * M) (bh : ∀ v < 4, |h v| ≤ 2 ^ 42 * M) (be : ∀ r < 8, ∀ v < 4, |e r v| ≤ E) (hE : 2 ^ 90 * M + E < 2 ^ top)
    (H : test2 c (Nat.add b.x0 negDen) (Nat.add b.x1 negDen) (Nat.add b.y0 negDen) (Nat.add b.y1 negDen) (Nat.add b.z0 negDen) (Nat.add b.z1 negDen) ex W00 W11 W22 W01 W10 W02 W20 W12 W21 nh
      (Nat.add nh (Nat.mul N1 one4)) = true) :
    (∀ v < 4, (c ≠ 1 → w 0 0 v - w 1 1 v - w 2 2 v - h v - 1 ≤ 0) ∧ (c ≠ 2 → w 1 1 v - w 0 0 v - w 2 2 v - h v - 1 ≤ 0) ∧
      (c ≠ 3 → w 2 2 v - w 0 0 v - w 1 1 v - h v - 1 ≤ 0)) ∧
      ∀ r < 8, ∀ v < 4, 0 ≤ e r v + 32768 * Fz w h (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) v := by
  have hnu : ((Nat.add nh (Nat.mul N1 one4) : ℕ) : ZMod M1) = P4 fun v => -h v + -1 := by
    rw [natAdd, natMul, Nat.cast_add, Nat.cast_mul, N1_cast, hnh, one4_cast]
    unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  unfold test2 test3 at H
  generalize Nat.add nh (Nat.mul N1 one4) = nu at hnu H
  rw [Bool.and_eq_true] at H
  obtain ⟨H, H'⟩ := H
  obtain ⟨tt, t0, t1, t2, a00, a01, a02, a11, a12, a22, H, P⟩ := prods_spec hc H
  constructor
  · have g : ∀ (a b d : ℕ → ℤ), (∀ v < 4, |-a v| < 2 ^ top) → (∀ v < 4, |-b v| < 2 ^ top) → (∀ v < 4, |-d v| < 2 ^ top) → ∀ x : ℕ,
        (x : ZMod M1) = P4 a + Bz (ZMod M1) ^ 4 * P4 b + Bz (ZMod M1) ^ 8 * P4 d → nn (Nat.mul N1 x) = true → ∀ v < 4, a v ≤ 0 ∧ b v ≤ 0 ∧ d v ≤ 0 := by
      intro a b d ha hb hd x hx hn v hv
      have g := nn_spec (f := fun r v => match r with | 0 => -a v | 1 => -b v | 2 => -d v | _ => 0)
        (by
          rw [natMul, Nat.cast_mul, N1_cast, hx]
          unfold P32 P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring)
        (fun r _ v hv => by split; exacts [ha v hv, hb v hv, hd v hv, by simp]) hn
      have g0 := g 0 (by norm_num) v hv; have g1 := g 1 (by norm_num) v hv; have g2 := g 2 (by norm_num) v hv
      simp only at g0 g1 g2
      exact ⟨by linarith, by linarith, by linarith⟩
    have z : ∀ v < 4, |-(0 : ℕ → ℤ) v| < 2 ^ top := fun v _ => by simp
    have E0 := (abs_nonneg _).trans (be 0 (by norm_num) 0 (by norm_num))
    have bd : ∀ i l j, ∀ v < 4, |-(w i i v + -(w l l v + w j j v) + (-h v + -1))| < 2 ^ top := fun i l j v hv => by
      have q := abs_le.mp (bh v hv)
      have k0 := abs_le.mp (bw i i v hv); have k1 := abs_le.mp (bw l l v hv); have k2 := abs_le.mp (bw j j v hv)
      rw [abs_lt]; constructor <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2, q.1, q.2]
    have b0 := bd 0 1 2; have b1 := bd 1 0 2; have b2 := bd 2 0 1
    unfold squares at H'
    intro v hv
    interval_cases c
    · obtain ⟨c0, c1, c2⟩ := g _ _ _ b0 b1 b2 _ (by
        simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, sb_cast, h00, h11, h22, hnu, P4_add, P4_neg, X4_cast, X8_cast]; ring) H' v hv
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
    · obtain ⟨c1, c2, -⟩ := g _ _ 0 b1 b2 z _ (by
        simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, sb_cast, h00, h11, h22, hnu, P4_add, P4_neg, X4_cast]; simp [P4]) H' v hv
      refine ⟨fun h => absurd rfl h, fun _ => ?_, fun _ => ?_⟩ <;> linarith
    · obtain ⟨c0, c2, -⟩ := g _ _ 0 b0 b2 z _ (by
        simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, sb_cast, h00, h11, h22, hnu, P4_add, P4_neg, X4_cast]; simp [P4]) H' v hv
      refine ⟨fun _ => ?_, fun h => absurd rfl h, fun _ => ?_⟩ <;> linarith
    · obtain ⟨c0, c1, -⟩ := g _ _ 0 b0 b1 z _ (by
        simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, sb_cast, h00, h11, h22, hnu, P4_add, P4_neg, X4_cast]; simp [P4]) H' v hv
      refine ⟨fun _ => ?_, fun _ => ?_, fun h => absurd rfl h⟩ <;> linarith
  · refine nn_spec (f := fun r v => e r v + 32768 * Fz w h (tC c b r) (uC c b 0 r) (uC c b 1 r) (uC c b 2 r) v) ?_ (fun r hr v hv => ?_) H
    · unfold quad
      simp only [natAdd, natMul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sb_cast, h00, h11, h22, h01, h10, h02, h20, h12, h21, hnh, hnu, he, P.tt, P.t0, P.t1, P.t2, P.a00, P.a01, P.a02,
        P.a11, P.a12, P.a22, P4_add, P4_neg, P8_mul, P32_add, P32_two, P32_den2]
      rfl
    · have d := cC_bd (c := c) o r
      have q := abs_le.mp (Fz_bd hM (fun i l => bw i l v hv) (bh v hv) d.1 (d.2 0) (d.2 1) (d.2 2))
      have k := abs_le.mp (be r hr v hv)
      rw [abs_lt]; constructor <;> linarith [q.1, q.2, k.1, k.2]

end Compact.Kernel

end
