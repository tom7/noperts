module

public import Mathlib

@[expose] public section

namespace Minimality.AstraA4

/-! ## (a) hole1 identity and the bound (1) -/

/-- depth of `x4 - x0 = (-D, b, c)` at the view `w = (1,o,0)` against the Gram matrix with diagonal
`(g,X,Y)` and off-diagonals `(-i,-j,-k)` (order 01, 02, 12). -/
def hole1 (g X Y i j k D b c o : ℝ) : ℝ :=
  -D * (g * 1 + (-i) * o + 0) + b * ((-i) * 1 + X * o + (-k) * 0) + c * ((-j) * 1 + (-k) * o + Y * 0)

def Fv (g i j D b c : ℝ) : ℝ := D * g + b * i + c * j
def Ev (X i k D b c : ℝ) : ℝ := b * X + D * i - c * k

theorem hole1_eq (g X Y i j k D b c o : ℝ) :
    hole1 g X Y i j k D b c o = o * Ev X i k D b c - Fv g i j D b c := by
  simp only [hole1, Fv, Ev]; ring

/-- bound (1), unnormalized: `C F >= D E + c(b-D) i + c C j + c D k` from the hole row
`b X <= C g + (C-b) i`, where `C = c - D`. -/
theorem bound1 {g X i j k D b c : ℝ} (hD : 0 < D)
    (hrow : b * X ≤ (c - D) * g + ((c - D) - b) * i) :
    D * Ev X i k D b c + c * (b - D) * i + c * (c - D) * j + c * D * k ≤
      (c - D) * Fv g i j D b c := by
  simp only [Ev, Fv]
  nlinarith [mul_le_mul_of_nonneg_left hrow hD.le]

/-- shape bounds `T0 <= T <= o` in cleared form: `D E <= C F` and `F <= o E`. -/
theorem bound_T {g X Y i j k D b c o : ℝ} (hD : 0 < D) (hbD : D ≤ b) (hc : 0 < c)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hCD : D < c)
    (hrow : b * X ≤ (c - D) * g + ((c - D) - b) * i)
    (hole : 0 ≤ hole1 g X Y i j k D b c o) :
    D * Ev X i k D b c ≤ (c - D) * Fv g i j D b c ∧
      Fv g i j D b c ≤ o * Ev X i k D b c := by
  refine ⟨?_, ?_⟩
  · have := bound1 (j := j) (k := k) hD hrow
    have h1 : 0 ≤ c * (b - D) * i := mul_nonneg (mul_nonneg hc.le (by linarith)) hi
    have h2 : 0 ≤ c * (c - D) * j := mul_nonneg (mul_nonneg hc.le (by linarith)) hj
    have h3 : 0 ≤ c * D * k := mul_nonneg (mul_nonneg hc.le hD.le) hk
    linarith
  · rw [hole1_eq] at hole; linarith

/-- positivity of `F` (so `E >= F/o > 0`) from `g > 0`. -/
theorem F_pos {g i j D b c : ℝ} (hg : 0 < g) (hD : 0 < D) (hb : 0 < b) (hc : 0 < c)
    (hi : 0 ≤ i) (hj : 0 ≤ j) : 0 < Fv g i j D b c := by
  simp only [Fv]
  nlinarith [mul_pos hD hg, mul_nonneg hb.le hi, mul_nonneg hc.le hj]

theorem E_pos {g X Y i j k D b c o : ℝ} (hg : 0 < g) (hD : 0 < D) (hb : 0 < b) (hc : 0 < c)
    (ho : 0 < o) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hole : 0 ≤ hole1 g X Y i j k D b c o) : 0 < Ev X i k D b c := by
  have hF := F_pos hg hD hb hc hi hj
  rw [hole1_eq] at hole
  by_contra hE; push Not at hE
  nlinarith [mul_nonneg ho.le (neg_nonneg.2 hE)]

/-! ## (b) reduction (2) of the M depth test -/

noncomputable def L52 (d e f T : ℝ) : ℝ := (d * T + 1 - e) / f
noncomputable def L65 (d e f T : ℝ) : ℝ := (e - d * T) / (1 - f)
noncomputable def L45 (a b c d e f T : ℝ) : ℝ := ((a - d) * T + e - b) / (c - f)

/-- depths at `M`: `z0 = -T, z1 = 0, z2 = 1, z6 = y`, `z4`, `z5`. -/
def z4 (a b c T y : ℝ) : ℝ := -a * T + b + c * y
def z5 (d e f T y : ℝ) : ℝ := -d * T + e + f * y

theorem z3_z5 {z0 z3 z4' z5' s t : ℝ} (hz : z3 = (1 - s - t) * z0 + s * z4' + t * z5') :
    z3 - z5' = s * (z4' - z5') + (s + t - 1) * (z5' - z0) := by rw [hz]; ring

/-- The five M gaps `5-1, 5-2, 6-5, 4-5, 3-5` hold iff `y > max(L52, L65, L45)`. -/
theorem M_reduce {a b c d e f s t T y z3 : ℝ} (hT : 0 < T) (hs : 0 < s) (hst : 1 ≤ s + t)
    (hf : 0 < f) (hf1 : f < 1) (hcf : f < c)
    (hz3 : z3 = (1 - s - t) * (-T) + s * z4 a b c T y + t * z5 d e f T y) :
    (0 < z5 d e f T y - 0 ∧ 0 < z5 d e f T y - 1 ∧ 0 < y - z5 d e f T y ∧
        0 < z4 a b c T y - z5 d e f T y ∧ 0 < z3 - z5 d e f T y) ↔
      (L52 d e f T < y ∧ L65 d e f T < y ∧ L45 a b c d e f T < y) := by
  have h1f : 0 < 1 - f := by linarith
  have hcf' : 0 < c - f := by linarith
  have k52 : 0 < z5 d e f T y - 1 ↔ L52 d e f T < y := by
    simp only [L52, z5]; rw [div_lt_iff₀ hf]; constructor <;> intro h <;> nlinarith
  have k65 : 0 < y - z5 d e f T y ↔ L65 d e f T < y := by
    simp only [L65, z5]; rw [div_lt_iff₀ h1f]; constructor <;> intro h <;> nlinarith
  have k45 : 0 < z4 a b c T y - z5 d e f T y ↔ L45 a b c d e f T < y := by
    simp only [L45, z4, z5]; rw [div_lt_iff₀ hcf']; constructor <;> intro h <;> nlinarith
  rw [← k52, ← k65, ← k45]
  constructor
  · rintro ⟨_, h2, h3, h4, _⟩; exact ⟨h2, h3, h4⟩
  · rintro ⟨h2, h3, h4⟩
    refine ⟨by linarith, h2, h3, h4, ?_⟩
    have eq1 := z3_z5 (z3 := z3) (s := s) (t := t) (z0 := -T) (z4' := z4 a b c T y) (z5' := z5 d e f T y) hz3
    rw [eq1]
    have : 0 < z5 d e f T y - -T := by linarith
    nlinarith [mul_nonneg hs.le h4.le, mul_nonneg (sub_nonneg.2 hst) this.le]

theorem L52_sub_L65 {d e f T : ℝ} (hf : 0 < f) (hf1 : f < 1) :
    L52 d e f T - L65 d e f T = (d * T - (e + f - 1)) / (f * (1 - f)) := by
  have : (1 - f) ≠ 0 := by linarith
  simp only [L52, L65]; field_simp; ring

theorem L52_sub_L45 {a b c d e f T : ℝ} (hf : 0 < f) (hcf : f < c) :
    L52 d e f T - L45 a b c d e f T =
      ((c * d - a * f) * T - c * (e - 1) - f * (1 - b)) / (f * (c - f)) := by
  have : (c - f) ≠ 0 := by linarith
  simp only [L52, L45]; field_simp; ring

/-- guard (3): `L52 >= L65` and `L52 >= L45` for `T >= T0 = D/C`. -/
theorem guard3 {a b c d e f D T : ℝ} (hf : 0 < f) (hf1 : f < 1) (hcf : f < c) (hd : 0 ≤ d)
    (hT : D / (c - D) ≤ T)
    (g1 : e + f - 1 ≤ d * (D / (c - D)))
    (g2 : 0 ≤ c * d - a * f)
    (g3 : c * (e - 1) + f * (1 - b) ≤ (c * d - a * f) * (D / (c - D))) :
    L65 d e f T ≤ L52 d e f T ∧ L45 a b c d e f T ≤ L52 d e f T := by
  have h1f : 0 < 1 - f := by linarith
  have hcf' : 0 < c - f := by linarith
  constructor
  · have := L52_sub_L65 (d := d) (e := e) (T := T) hf hf1
    have h : 0 ≤ L52 d e f T - L65 d e f T := by
      rw [this]; apply div_nonneg _ (by positivity); nlinarith [mul_le_mul_of_nonneg_left hT hd]
    linarith
  · have := L52_sub_L45 (a := a) (b := b) (c := c) (d := d) (e := e) (T := T) hf hcf
    have h : 0 ≤ L52 d e f T - L45 a b c d e f T := by
      rw [this]; apply div_nonneg _ (by positivity); nlinarith [mul_le_mul_of_nonneg_left hT g2]
    linarith

/-- every M failure implies `5-2` fails, under the guard. -/
theorem M_fail_52 {a b c d e f s t T y z3 D : ℝ} (hT : 0 < T) (hs : 0 < s) (hst : 1 ≤ s + t)
    (hf : 0 < f) (hf1 : f < 1) (hcf : f < c) (hd : 0 ≤ d)
    (hTD : D / (c - D) ≤ T)
    (g1 : e + f - 1 ≤ d * (D / (c - D))) (g2 : 0 ≤ c * d - a * f)
    (g3 : c * (e - 1) + f * (1 - b) ≤ (c * d - a * f) * (D / (c - D)))
    (hz3 : z3 = (1 - s - t) * (-T) + s * z4 a b c T y + t * z5 d e f T y)
    (hfail : ¬ (0 < z5 d e f T y - 0 ∧ 0 < z5 d e f T y - 1 ∧ 0 < y - z5 d e f T y ∧
        0 < z4 a b c T y - z5 d e f T y ∧ 0 < z3 - z5 d e f T y)) :
    ¬ 0 < z5 d e f T y - 1 := by
  intro h52
  apply hfail
  rw [M_reduce hT hs hst hf hf1 hcf hz3]
  obtain ⟨u1, u2⟩ := guard3 (a := a) (b := b) (e := e) hf hf1 hcf hd hTD g1 g2 g3
  have k52 : L52 d e f T < y := by
    simp only [L52, z5] at h52 ⊢; rw [div_lt_iff₀ hf]; nlinarith
  exact ⟨k52, lt_of_le_of_lt u1 k52, lt_of_le_of_lt u2 k52⟩

/-! ## (c) R4: `F1a < tau Dd` gives the six strict rows -/

def cd3 (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) : ℝ :=
  (u1 * v2 - u2 * v1) * w0 + (u2 * v0 - u0 * v2) * w1 + (u0 * v1 - u1 * v0) * w2

def xi0 (p a d : ℝ) : Fin 7 → ℝ := ![1, 0, 0, p, a, d, 0]
def xi1 (q b e : ℝ) : Fin 7 → ℝ := ![0, 0, 1, q, b, e, 0]
def xi2 (r c f : ℝ) : Fin 7 → ℝ := ![0, 0, 0, r, c, f, 1]

def crimF (X0 X1 X2 : Fin 7 → ℝ) (w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  cd3 (X0 B - X0 A) (X1 B - X1 A) (X2 B - X2 A) (X0 m - X0 A) (X1 m - X1 A) (X2 m - X2 A) w0 w1 w2

def cr (p q r a b c d e f w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  crimF (xi0 p a d) (xi1 q b e) (xi2 r c f) w0 w1 w2 A B m

/-- same shape as `Minimality.Cell1E9EP.crow`, with `Dd`, `F1a` abstract reals. -/
def crow (p q r a b c d e f o Dd F1a : ℝ) (A B m : Fin 7) : ℝ :=
  cr p q r a b c d e f 1 o 0 A B m * Dd + cr p q r a b c d e f 0 (-1) 1 A B m * F1a

section vals
variable (p q r a b c d e f o Z : ℝ)
theorem v024 : cr p q r a b c d e f 1 (o - Z) Z 0 2 4 = c * (1 + o) - Z * (a + b + c - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v025 : cr p q r a b c d e f 1 (o - Z) Z 0 2 5 = f * (1 + o) - Z * (d + e + f - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v640 : cr p q r a b c d e f 1 (o - Z) Z 6 4 0 = (o - Z) * (a + c - 1) - b * (1 + Z) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v645 : cr p q r a b c d e f 1 (o - Z) Z 6 4 5 =
    b * (f - 1) - (c - 1) * e + (o - Z) * ((c - 1) * d - a * (f - 1)) + Z * (a * e - b * d) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v643 : cr p q r a b c d e f 1 (o - Z) Z 6 4 3 =
    b * (r - 1) - (c - 1) * q + (o - Z) * ((c - 1) * p - a * (r - 1)) + Z * (a * q - b * p) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v405 : cr p q r a b c d e f 1 (o - Z) Z 4 0 5 =
    (c * e - b * f) + (o - Z) * (-c * (d - a) - (1 - a) * (f - c)) +
      Z * ((1 - a) * (e - b) + b * (d - a)) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
end vals

/-- the row at `Z = F1a/Dd`, cleared by `Dd`. -/
theorem crow_eq (p q r a b c d e f o Dd F1a : ℝ) (hD : 0 < Dd) (A B m : Fin 7) :
    crow p q r a b c d e f o Dd F1a A B m =
      Dd * cr p q r a b c d e f 1 (o - F1a / Dd) (F1a / Dd) A B m := by
  have : ∀ Z : ℝ, cr p q r a b c d e f 1 (o - Z) Z A B m =
      cr p q r a b c d e f 1 o 0 A B m + Z * cr p q r a b c d e f 0 (-1) 1 A B m := by
    intro Z; simp [cr, crimF, cd3]; ring
  rw [this, crow]; field_simp

theorem tau_pos {o m n : ℝ} (ho : 0 < o) (hom : 1 < o * m) (hm : 0 < m) (hn : 0 < n) :
    0 < min ((o * m - 1) / (m + 1)) ((1 + o) / (n + 1)) := by
  apply lt_min
  · apply div_pos <;> linarith
  · apply div_pos <;> linarith

/-- The six strict row values at `w = (1, o - Z, Z)` for `0 <= Z < tau`. -/
theorem six_rows {p q r a b c d e f o s t m n h l Z : ℝ}
    (ho : 0 < o) (ht : 0 < t) (hst : 1 ≤ s + t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hw : p * o = q + r - 1) (ha : a < 1) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hm : m * b = a + c - 1) (hn : n * f = d + e - 1) (hn0 : 0 < n) (hom : 1 < o * m)
    (h236 : b + c - 1 < a * o)
    (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hh : a + h * b + l * c = 1) (hh2 : d + h * e + l * f = 1) (hh1 : h < 1) (hl1 : l < 1)
    (hceb : 0 < c * e - b * f)
    (hZ : 0 ≤ Z) (hZt : Z < min ((o * m - 1) / (m + 1)) ((1 + o) / (n + 1))) :
    0 < cr p q r a b c d e f 1 (o - Z) Z 6 4 0 ∧ 0 < cr p q r a b c d e f 1 (o - Z) Z 0 2 4 ∧
    0 < cr p q r a b c d e f 1 (o - Z) Z 0 2 5 ∧ 0 < cr p q r a b c d e f 1 (o - Z) Z 4 0 5 ∧
    0 < cr p q r a b c d e f 1 (o - Z) Z 6 4 5 ∧ 0 < cr p q r a b c d e f 1 (o - Z) Z 6 4 3 := by
  have hm0 : 0 < m := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ho.le h]
  obtain ⟨hZ1, hZ2⟩ := lt_min_iff.1 hZt
  rw [lt_div_iff₀ (by linarith)] at hZ1 hZ2
  have hZo : Z < o := by nlinarith
  -- [640] and [025]
  have e640 : cr p q r a b c d e f 1 (o - Z) Z 6 4 0 = b * (o * m - 1 - (m + 1) * Z) := by
    rw [v640]; linear_combination (-(o - Z)) * hm
  have e025 : cr p q r a b c d e f 1 (o - Z) Z 0 2 5 = f * (1 + o - (n + 1) * Z) := by
    rw [v025]; linear_combination (Z) * hn
  have P640 : 0 < cr p q r a b c d e f 1 (o - Z) Z 6 4 0 := by
    rw [e640]; exact mul_pos hb (by nlinarith)
  have P025 : 0 < cr p q r a b c d e f 1 (o - Z) Z 0 2 5 := by
    rw [e025]; exact mul_pos hf (by nlinarith)
  have P024 : 0 < cr p q r a b c d e f 1 (o - Z) Z 0 2 4 := by
    have : cr p q r a b c d e f 1 (o - Z) Z 0 2 4 =
        cr p q r a b c d e f 1 (o - Z) Z 6 4 0 + (c + b + o * (1 - a)) := by
      rw [v024, v640]; ring
    rw [this]; nlinarith [mul_pos ho (sub_pos.2 ha)]
  -- [643]
  have K : 0 < a * o - b - c + 1 := by linarith
  have P643 : 0 < cr p q r a b c d e f 1 (o - Z) Z 6 4 3 := by
    have eq1 : o * cr p q r a b c d e f 1 (o - Z) Z 6 4 3 =
        (o - Z) * ((1 - r) * (a * o - b - c + 1)) + Z * (q * (a * o - b - c + 1)) := by
      rw [v643]; linear_combination ((o - Z) * (c - 1) - Z * b) * hw
    have : 0 < o * cr p q r a b c d e f 1 (o - Z) Z 6 4 3 := by
      rw [eq1]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hZo) (mul_pos (sub_pos.2 hr1) K))
        (mul_nonneg hZ (mul_pos hq0 K).le)
    exact pos_of_mul_pos_right this ho.le
  -- [645]
  have P645 : 0 < cr p q r a b c d e f 1 (o - Z) Z 6 4 5 := by
    have eq1 : t * cr p q r a b c d e f 1 (o - Z) Z 6 4 5 =
        cr p q r a b c d e f 1 (o - Z) Z 6 4 3 + (s + t - 1) * cr p q r a b c d e f 1 (o - Z) Z 6 4 0 := by
      rw [v645, v643, v640, hp, hq, hr]; ring
    have : 0 < t * cr p q r a b c d e f 1 (o - Z) Z 6 4 5 := by
      rw [eq1]; exact add_pos_of_pos_of_nonneg P643 (mul_nonneg (by linarith) P640.le)
    exact pos_of_mul_pos_right this ht.le
  -- [405]
  have hplane : p + h * q + l * r = 1 := by
    subst hp hq hr; linear_combination s * hh + t * hh2
  have eh : h * (c * e - b * f) = c * (1 - d) - (1 - a) * f := by
    linear_combination c * hh2 - f * hh
  have el : l * (c * e - b * f) = (1 - a) * e - b * (1 - d) := by
    linear_combination e * hh - b * hh2
  have e405 : cr p q r a b c d e f 1 (o - Z) Z 4 0 5 =
      (c * e - b * f) * (1 + h * (o - Z) + l * Z) := by
    rw [v405]; linear_combination (-(o - Z)) * eh - Z * el
  have g0 : 0 < 1 + h * o := by
    have : p * (1 + h * o) = (1 - r) * (1 - h) + r * (1 - l) := by
      linear_combination h * hw + hplane
    have h2 : 0 < p * (1 + h * o) := by
      rw [this]; exact add_pos (mul_pos (sub_pos.2 hr1) (sub_pos.2 hh1)) (mul_pos hr0 (sub_pos.2 hl1))
    exact pos_of_mul_pos_right h2 hp0.le
  have g1 : 0 < 1 + l * o := by
    have : p * (1 + l * o) = (1 - q) * (1 - l) + q * (1 - h) := by
      linear_combination l * hw + hplane
    have h2 : 0 < p * (1 + l * o) := by
      rw [this]; exact add_pos (mul_pos (sub_pos.2 hq1) (sub_pos.2 hl1)) (mul_pos hq0 (sub_pos.2 hh1))
    exact pos_of_mul_pos_right h2 hp0.le
  have P405 : 0 < cr p q r a b c d e f 1 (o - Z) Z 4 0 5 := by
    rw [e405]
    apply mul_pos hceb
    have : o * (1 + h * (o - Z) + l * Z) = (o - Z) * (1 + h * o) + Z * (1 + l * o) := by ring
    have h3 : 0 < o * (1 + h * (o - Z) + l * Z) := by
      rw [this]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hZo) g0) (mul_nonneg hZ g1.le)
    exact pos_of_mul_pos_right h3 ho.le
  exact ⟨P640, P024, P025, P405, P645, P643⟩

/-- The cleared rows `crow` all positive when `0 <= F1a < tau * Dd`; then `Dd > 0` is automatic. -/
theorem R4_rows {p q r a b c d e f o s t m n h l Dd F1a : ℝ}
    (ho : 0 < o) (ht : 0 < t) (hst : 1 ≤ s + t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hw : p * o = q + r - 1) (ha : a < 1) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hm : m * b = a + c - 1) (hn : n * f = d + e - 1) (hn0 : 0 < n) (hom : 1 < o * m)
    (h236 : b + c - 1 < a * o)
    (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hh : a + h * b + l * c = 1) (hh2 : d + h * e + l * f = 1) (hh1 : h < 1) (hl1 : l < 1)
    (hceb : 0 < c * e - b * f)
    (hF : 0 ≤ F1a) (h9 : F1a < min ((o * m - 1) / (m + 1)) ((1 + o) / (n + 1)) * Dd) :
    0 < Dd ∧
    0 < crow p q r a b c d e f o Dd F1a 6 4 0 ∧ 0 < crow p q r a b c d e f o Dd F1a 0 2 4 ∧
    0 < crow p q r a b c d e f o Dd F1a 0 2 5 ∧ 0 < crow p q r a b c d e f o Dd F1a 4 0 5 ∧
    0 < crow p q r a b c d e f o Dd F1a 6 4 5 ∧ 0 < crow p q r a b c d e f o Dd F1a 6 4 3 := by
  have hm0 : 0 < m := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ho.le h]
  have htau := tau_pos ho hom hm0 hn0
  have hD : 0 < Dd := by
    by_contra h; push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos htau.le h]
  have hZt : F1a / Dd < min ((o * m - 1) / (m + 1)) ((1 + o) / (n + 1)) := by
    rw [div_lt_iff₀ hD]; exact h9
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := six_rows ho ht hst hp hq hr hw ha hb hc hf hm hn hn0 hom
    h236 hp0 hq0 hq1 hr0 hr1 hh hh2 hh1 hl1 hceb (div_nonneg hF hD.le) hZt
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [crow_eq _ _ _ _ _ _ _ _ _ _ _ _ hD] <;>
    exact mul_pos hD ‹_›

/-- `F1a >= tau Dd` is the affine row (10). -/
theorem row10 {g X i j k o tau : ℝ} :
    tau * (X + i - j + k) ≤ o * X - g + (o - 1) * i ↔
      g ≤ (o - tau) * X + (o - 1 - tau) * i + tau * (j - k) := by
  constructor <;> intro h <;> nlinarith

/-- `K5 > b` and the strict `046` side at `5` give `ce - bf > 0`. -/
theorem ceb_pos {b c d e f D m : ℝ} (hm : m * b = c - D) (hK5 : b < b * d + D * e)
    (hs : d - m * e + f < 1) (hb : 0 < b) : 0 < c * e - b * f := by
  have : b * (d + f - 1) < (c - D) * e := by
    have h1 := mul_lt_mul_of_pos_left hs hb
    have h2 : m * b * e = (c - D) * e := by rw [hm]
    nlinarith [h1, h2]
  nlinarith

end Minimality.AstraA4
