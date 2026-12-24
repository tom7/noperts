module

public import DeltoidalHexecontahedron
public import MinimalityExtra.DifferenceBody

/-!
# Noperts near the deltoidal hexecontahedron

The deltoidal hexecontahedron `C` is centrally symmetric.  This file gives a family of solids `W s`, `s` a
small real number, with `W 0 = C` and

  `W s - W s = 2 C`  for all small `s`.

So the difference body of `W s` is a deltoidal hexecontahedron.  If that is a nopert, so is `W s`
(`MinimalityExtra.isNopert_of_differences`).  For `s ≠ 0` the solid `W s` has no center of symmetry, so it is
not similar to `C`.  It has 62 vertices, and they tend to those of `C` as `s` tends to `0`.

**The family.**  Let `n_f`, for the 60 facets `f` of `C`, be the outer normals, all with `n_f · x = h` on the
facet.  Give the facet `f` the support number `h + s η_f`, where `η` is odd: opposite facets move in the same
direction.  For the `η` used here all the facets at each vertex still meet in one point: The vertex `v` goes to
`v + s d_v`, and `d_{-v} = d_v`.  Here `η_f` is `4`, `-4` or `0`; it is not zero for 20 facets.

**The difference body.**  For small `s` all points of `W s` satisfy `n_f · x ≤ h + s η_f`.  So a difference of two
points satisfies `n_f · x ≤ (h + s η_f) + (h - s η_f) = 2 h` for all `f`, and lies in `2 C`.  Conversely
`2 v = (v + s d_v) - (-v + s d_{-v})` for every vertex `v` of `C`.

**The facets of `C`.**  That the 60 inequalities `n_f · x ≤ h` describe `C` is shown with a table of the
vertices `a, b, c, d` of each facet and its four neighbors.  Given `x`, take the facet `f` with the largest
`n_f · x`.  Since `a × b` is a positive multiple of `n_f - n_g` for the neighbor `g` at the edge `ab`, the
point `x` is in the cone over the facet.  The diagonal `ac` splits it into two simplicial cones.

The checks are integer computations in `ℤ[√5]`, done by the kernel.
-/

@[expose] public section

open scoped Topology Pointwise

namespace DeltoidalHexecontahedron.Deformation

open DH Filter

/-! ### Arithmetic in `ℤ[√5]` -/

/-- The number `re + im √5`. -/
structure Z5 where
  re : ℤ
  im : ℤ
deriving DecidableEq

/-- Vectors over `ℤ[√5]`. -/
abbrev ZV := Fin 3 → Z5

namespace Z5
def neg (a : Z5) : Z5 := ⟨-a.re, -a.im⟩
def sub (a b : Z5) : Z5 := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : Z5) : Z5 := ⟨a.re * b.re + 5 * (a.im * b.im), a.re * b.im + a.im * b.re⟩
/-- The number is positive. -/
def pos (a : Z5) : Bool :=
  if 0 ≤ a.re then
    if 0 ≤ a.im then decide (a.re ≠ 0) || decide (a.im ≠ 0) else decide (5 * (a.im * a.im) < a.re * a.re)
  else decide (0 < a.im) && decide (a.re * a.re < 5 * (a.im * a.im))
/-- The real value. -/
noncomputable def val (a : Z5) : ℝ := a.re + a.im * √5
end Z5

open Z5

theorem h55 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
theorem h5 : (0 : ℝ) < √5 := by positivity

theorem val_neg (a : Z5) : (neg a).val = -a.val := by simp [neg, val]; ring
theorem val_sub (a b : Z5) : (sub a b).val = a.val - b.val := by simp [sub, val]; ring
theorem val_mul (a b : Z5) : (mul a b).val = a.val * b.val := by
  simp only [mul, val]; push_cast; linear_combination (-(a.im : ℝ) * b.im) * h55

theorem val_pos {a : Z5} (h : a.pos = true) : 0 < a.val := by
  have h1 := h5
  have h2 := h55
  unfold pos at h
  unfold val
  split_ifs at h with h3 h4
  · have h3' : (0 : ℝ) ≤ a.re := by exact_mod_cast h3
    have h4' : (0 : ℝ) ≤ a.im := by exact_mod_cast h4
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have : (0 : ℝ) < a.re := lt_of_le_of_ne h3' (by exact_mod_cast h.symm)
      positivity
    · have : (0 : ℝ) < a.im := lt_of_le_of_ne h4' (by exact_mod_cast h.symm)
      positivity
  · have h3' : (0 : ℝ) ≤ a.re := by exact_mod_cast h3
    have h : 5 * ((a.im : ℝ) * a.im) < a.re * a.re := by exact_mod_cast of_decide_eq_true h
    have : -(a.im * √5) < (a.re : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 h3' ?_
      linear_combination h + (a.im : ℝ) ^ 2 * h2
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h4 : (0 : ℝ) < a.im := by exact_mod_cast h.1
    have h : (a.re : ℝ) * a.re < 5 * ((a.im : ℝ) * a.im) := by exact_mod_cast h.2
    have : -(a.re : ℝ) < a.im * √5 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      linear_combination h - (a.im : ℝ) ^ 2 * h2
    linarith

def dotZ (a b : ZV) : Z5 :=
  ⟨(a 0).re * (b 0).re + (a 1).re * (b 1).re + (a 2).re * (b 2).re +
      5 * ((a 0).im * (b 0).im + (a 1).im * (b 1).im + (a 2).im * (b 2).im),
    (a 0).re * (b 0).im + (a 1).re * (b 1).im + (a 2).re * (b 2).im +
      ((a 0).im * (b 0).re + (a 1).im * (b 1).re + (a 2).im * (b 2).re)⟩

def crossZ (a b : ZV) : ZV :=
  ![sub (mul (a 1) (b 2)) (mul (a 2) (b 1)), sub (mul (a 2) (b 0)) (mul (a 0) (b 2)),
    sub (mul (a 0) (b 1)) (mul (a 1) (b 0))]

def veq (a b : ZV) : Bool := decide (a 0 = b 0) && decide (a 1 = b 1) && decide (a 2 = b 2)

theorem eq_of_veq {a b : ZV} (h : veq a b = true) : a = b := by
  simp only [veq, Bool.and_eq_true, decide_eq_true_eq] at h
  funext i
  fin_cases i
  exacts [h.1.1, h.1.2, h.2]

/-- The inner product, written out. -/
def dotR (a b : ℝ³) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def crossR (a b : ℝ³) : ℝ³ := !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The real vector. -/
noncomputable def rv (a : ZV) : ℝ³ := WithLp.toLp 2 fun i => (a i).val

theorem dotR_add (a b c : ℝ³) : dotR a (b + c) = dotR a b + dotR a c := by simp [dotR]; ring
theorem dotR_smul (a b : ℝ³) (t : ℝ) : dotR a (t • b) = t * dotR a b := by simp [dotR]; ring
theorem dotR_sub (a b c : ℝ³) : dotR a (b - c) = dotR a b - dotR a c := by simp [dotR]; ring
theorem continuous_dotR (a : ℝ³) : Continuous (dotR a) := by unfold dotR; fun_prop

theorem val_dotZ (a b : ZV) : (dotZ a b).val = dotR (rv a) (rv b) := by
  simp only [dotZ, dotR, rv, val]
  push_cast
  linear_combination (-(((a 0).im : ℝ) * (b 0).im + (a 1).im * (b 1).im + (a 2).im * (b 2).im)) * h55

theorem rv_crossZ (a b : ZV) : rv (crossZ a b) = crossR (rv a) (rv b) := by
  ext i
  fin_cases i <;> simp [rv, crossZ, crossR, val_sub, val_mul]

/-! ### The vertices, their moves and the facets -/

/-- Vertices: generator, signs, cyclic shift, as in `DH.mcPoint` (the 62 points, some repeated). -/
abbrev T := Fin 5 × Fin 8 × Fin 3
/-- Facets: generator, signs, cyclic shift (60 facets, some repeated). -/
abbrev F := Fin 3 × Fin 8 × Fin 3

def flip (b : Bool) (a : Z5) : Z5 := if b then neg a else a

theorem val_flip (b : Bool) (a : Z5) : (flip b a).val = (if b then -1 else 1) * a.val := by
  cases b <;> simp [flip, val_neg]

/-- `132` times the generating points. -/
def genZ : Fin 5 → ZV :=
  ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 132⟩],
    ![⟨0, 0⟩, ⟨90, 6⟩, ⟨150, 54⟩],
    ![⟨110, 22⟩, ⟨0, 0⟩, ⟨110, 66⟩],
    ![⟨165, -33⟩, ⟨0, 66⟩, ⟨165, 33⟩],
    ![⟨60, 48⟩, ⟨60, 48⟩, ⟨60, 48⟩]]

/-- `132` times the vertex `t`. -/
def vZ (t : T) : ZV := fun i => flip (signOf t.2.1 (i + t.2.2)) (genZ t.1 (i + t.2.2))

/-- `132` times the moves of the vertices with nonnegative coordinates, by generator and shift. -/
def moveZ : Fin 5 → Fin 3 → ZV :=
  ![![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨264, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![![⟨0, 0⟩, ⟨96, 24⟩, ⟨72, -48⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨264, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨-44, 44⟩, ⟨132, -44⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    ![![⟨165, -99⟩, ⟨-99, 99⟩, ⟨132, -66⟩], ![⟨-165, 33⟩, ⟨66, 0⟩, ⟨297, -99⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
    fun _ => ![⟨-90, -6⟩, ⟨-24, 60⟩, ⟨42, -6⟩]]

/-- `132` times the move of the vertex `t`.  The family is symmetric in the planes `x = 0` and `y = 0`, and
opposite vertices have the same move. -/
def dZ (t : T) : ZV := fun i =>
  flip (if i = 2 then false else xor (signOf t.2.1 (i + t.2.2)) (signOf t.2.1 (2 + t.2.2))) (moveZ t.1 t.2.2 i)

/-- The generating facet normals. -/
def normZ : Fin 3 → ZV :=
  ![![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 2⟩], ![⟨3, 1⟩, ⟨1, 1⟩, ⟨2, 2⟩], ![⟨5, 1⟩, ⟨0, 0⟩, ⟨3, 1⟩]]

/-- The outer normal of the facet `f`. -/
def nZ (f : F) : ZV := fun i => flip (signOf f.2.1 (i + f.2.2)) (normZ f.1 (i + f.2.2))

/-- The rate `η` of the support number of the facet `f`. -/
def eta (f : F) : ℤ := if f.2.2 = 1 then (if signOf f.2.1 (2 + f.2.2) then -4 else 4) else 0

/-- `132 h`, where `h = 10 + 4 √5` is the support number of all facets of `C`. -/
def hZ : Z5 := ⟨1320, 528⟩

def tOf (n : ℕ) : T := (Fin.ofNat 5 (n / 24), Fin.ofNat 8 (n / 3 % 8), Fin.ofNat 3 (n % 3))
def fOf (n : ℕ) : F := (Fin.ofNat 3 (n / 24), Fin.ofNat 8 (n / 3 % 8), Fin.ofNat 3 (n % 3))

/-- One row for each `f : F`: the vertices `a, b, c, d` of the facet, counterclockwise from outside, and the
neighbors at the edges `ab`, `bc`, `cd`, `da`. -/
def rows : List (List ℕ) := [
  [48, 72, 24, 0, 24, 49, 3, 6], [49, 73, 25, 1, 25, 50, 4, 7], [50, 74, 26, 2, 26, 48, 5, 8],
  [51, 0, 24, 75, 9, 0, 49, 27], [52, 1, 25, 76, 10, 1, 50, 28], [53, 2, 26, 77, 11, 2, 48, 29],
  [48, 0, 30, 78, 0, 9, 61, 30], [49, 1, 31, 79, 1, 10, 62, 31], [50, 2, 32, 80, 2, 11, 60, 32],
  [51, 81, 30, 0, 33, 61, 6, 3], [52, 82, 31, 1, 34, 62, 7, 4], [53, 83, 32, 2, 35, 60, 8, 5],
  [60, 12, 36, 84, 18, 15, 52, 36], [61, 13, 37, 85, 19, 16, 53, 37], [62, 14, 38, 86, 20, 17, 51, 38],
  [63, 87, 36, 12, 39, 52, 12, 21], [64, 88, 37, 13, 40, 53, 13, 22], [65, 89, 38, 14, 41, 51, 14, 23],
  [60, 90, 42, 12, 42, 64, 21, 12], [61, 91, 43, 13, 43, 65, 22, 13], [62, 92, 44, 14, 44, 63, 23, 14],
  [63, 12, 42, 93, 15, 18, 64, 45], [64, 13, 43, 94, 16, 19, 65, 46], [65, 14, 44, 95, 17, 20, 63, 47],
  [48, 74, 96, 72, 48, 26, 25, 0], [49, 72, 96, 73, 49, 24, 26, 1], [50, 73, 96, 74, 50, 25, 24, 2],
  [51, 75, 99, 86, 3, 31, 38, 51], [52, 76, 100, 84, 4, 32, 36, 52], [53, 77, 101, 85, 5, 30, 37, 53],
  [48, 78, 101, 77, 6, 37, 29, 48], [49, 79, 99, 75, 7, 38, 27, 49], [50, 80, 100, 76, 8, 36, 28, 50],
  [51, 89, 105, 81, 51, 41, 43, 9], [52, 87, 106, 82, 52, 39, 44, 10], [53, 88, 107, 83, 53, 40, 42, 11],
  [60, 84, 100, 80, 12, 28, 32, 60], [61, 85, 101, 78, 13, 29, 30, 61], [62, 86, 99, 79, 14, 27, 31, 62],
  [63, 92, 106, 87, 63, 44, 34, 15], [64, 90, 107, 88, 64, 42, 35, 16], [65, 91, 105, 89, 65, 43, 33, 17],
  [60, 83, 107, 90, 60, 35, 40, 18], [61, 81, 105, 91, 61, 33, 41, 19], [62, 82, 106, 92, 62, 34, 39, 20],
  [63, 93, 117, 95, 21, 46, 47, 63], [64, 94, 117, 93, 22, 47, 45, 64], [65, 95, 117, 94, 23, 45, 46, 65],
  [48, 77, 26, 74, 30, 5, 2, 24], [49, 75, 24, 72, 31, 3, 0, 25], [50, 76, 25, 73, 32, 4, 1, 26],
  [51, 86, 38, 89, 27, 14, 17, 33], [52, 84, 36, 87, 28, 12, 15, 34], [53, 85, 37, 88, 29, 13, 16, 35],
  [48, 77, 26, 74, 30, 5, 2, 24], [49, 75, 24, 72, 31, 3, 0, 25], [50, 76, 25, 73, 32, 4, 1, 26],
  [51, 86, 38, 89, 27, 14, 17, 33], [52, 84, 36, 87, 28, 12, 15, 34], [53, 85, 37, 88, 29, 13, 16, 35],
  [60, 80, 32, 83, 36, 8, 11, 42], [61, 78, 30, 81, 37, 6, 9, 43], [62, 79, 31, 82, 38, 7, 10, 44],
  [63, 95, 44, 92, 45, 23, 20, 39], [64, 93, 42, 90, 46, 21, 18, 40], [65, 94, 43, 91, 47, 22, 19, 41],
  [60, 80, 32, 83, 36, 8, 11, 42], [61, 78, 30, 81, 37, 6, 9, 43], [62, 79, 31, 82, 38, 7, 10, 44],
  [63, 95, 44, 92, 45, 23, 20, 39], [64, 93, 42, 90, 46, 21, 18, 40], [65, 94, 43, 91, 47, 22, 19, 41]]

/-- One name for each of the 62 vertices. -/
def reps : List ℕ := [
  0, 1, 2, 12, 13, 14, 24, 25, 26, 30, 31, 32, 36, 37, 38, 42, 43, 44, 48, 49, 50, 51, 52, 53,
  60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
  90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 105, 106, 107, 117]

def ent (f : F) (i : ℕ) : ℕ := (rows.getD (f.1.val * 24 + f.2.1.val * 3 + f.2.2.val) []).getD i 0
/-- The vertex number `i` of the facet `f`. -/
def corner (f : F) (i : ℕ) : T := tOf (ent f i)
/-- The neighbor number `i` of the facet `f`. -/
def nbr (f : F) (i : ℕ) : F := fOf (ent f (4 + i))

/-! ### The checks -/

def allT : List T :=
  (List.finRange 5).flatMap fun g => (List.finRange 8).flatMap fun s => (List.finRange 3).map fun k => (g, s, k)
def allF : List F :=
  (List.finRange 3).flatMap fun g => (List.finRange 8).flatMap fun s => (List.finRange 3).map fun k => (g, s, k)
def R : List T := reps.map tOf

theorem mem_allT (t : T) : t ∈ allT := by simp [allT]
theorem mem_allF (f : F) : f ∈ allF := by simp [allF]

/-- `a × b` is `m (n_f - n_g)`. -/
def edgeOK (f g : F) (m : Z5) (a b : ZV) : Bool :=
  veq (crossZ a b) fun i => mul m (sub (nZ f i) (nZ g i))

def rowOK (f : F) : Bool :=
  let a := vZ (corner f 0); let b := vZ (corner f 1); let c := vZ (corner f 2); let d := vZ (corner f 3)
  decide (dotZ (nZ f) a = hZ) && decide (dotZ (nZ f) b = hZ) && decide (dotZ (nZ f) c = hZ) &&
  decide (dotZ (nZ f) d = hZ) &&
  edgeOK f (nbr f 0) ⟨3630, 3630⟩ a b && edgeOK f (nbr f 1) ⟨990, 2970⟩ b c &&
  edgeOK f (nbr f 2) ⟨990, 2970⟩ c d && edgeOK f (nbr f 3) ⟨3630, 3630⟩ d a &&
  pos (dotZ (crossZ a b) c) && pos (dotZ (crossZ a c) d)

/-- The vertex `t` lies on the facet `f` and stays on it, or it lies strictly inside the facet plane. -/
def sideOK (f : F) (t : T) : Bool :=
  (decide (dotZ (nZ f) (vZ t) = hZ) && decide (dotZ (nZ f) (dZ t) = ⟨132 * eta f, 0⟩)) ||
    pos (sub hZ (dotZ (nZ f) (vZ t)))

theorem rows_ok : allF.all rowOK = true := by decide +kernel
theorem reps_ok : (allT.all fun t => R.any fun r => veq (vZ r) (vZ t) && veq (dZ r) (dZ t)) = true := by
  decide +kernel
theorem sides_ok : (allF.all fun f => R.all (sideOK f)) = true := by decide +kernel
theorem sharp_ok : (R.all fun t => R.all fun t' => decide (t = t') ||
    pos (sub (dotZ (vZ t) (vZ t)) (dotZ (vZ t) (vZ t')))) = true := by decide +kernel
theorem card_R : R.toFinset.card = 62 := by decide +kernel

/-! ### The solid `C` is given by its facets -/

theorem val_genZ (g : Fin 5) (i : Fin 3) : (genZ g i).val = 132 * mcGen g i := by
  fin_cases g <;> fin_cases i <;> simp [genZ, val, mcGen, C0, C1, C2, C3, C4, C5, C6, C7, C8] <;> ring

theorem rv_vZ (t : T) : rv (vZ t) = (132 : ℝ) • mcPoint t.1 t.2.1 t.2.2 := by
  ext i
  simp only [rv, vZ, mcPoint, val_flip, val_genZ, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The outer normal of the facet `f`, as a real vector. -/
noncomputable def nR (f : F) : ℝ³ := rv (nZ f)

/-- The support number of the facets of `C`. -/
noncomputable def h : ℝ := 10 + 4 * √5

theorem h_pos : 0 < h := by unfold h; positivity
theorem val_hZ : hZ.val = 132 * h := by simp [hZ, val, h]; ring

theorem mem_of_cone {S : Set ℝ³} (hS : Convex ℝ S) {a b c n x : ℝ³} {k : ℝ} (hk : 0 < k) (h0 : 0 ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (na : dotR n a = k) (nb : dotR n b = k) (nc : dotR n c = k)
    (nx : dotR n x ≤ k) (hd : 0 < dotR (crossR a b) c) (h1 : 0 ≤ dotR (crossR b c) x)
    (h2 : 0 ≤ dotR (crossR c a) x) (h3 : 0 ≤ dotR (crossR a b) x) : x ∈ S := by
  set D := dotR (crossR a b) c with hD
  set α := dotR (crossR b c) x / D with hα
  set β := dotR (crossR c a) x / D with hβ
  set γ := dotR (crossR a b) x / D with hγ
  have hx : x = α • a + β • b + γ • c := by
    have hD' := hd.ne'
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hα, hβ, hγ]
    field_simp
    rw [hD]
    fin_cases i <;> simp [dotR, crossR] <;> ring
  have hs : α + β + γ ≤ 1 := by
    rw [hx, dotR_add, dotR_add, dotR_smul, dotR_smul, dotR_smul, na, nb, nc] at nx
    nlinarith
  have := hS.sum_mem (t := Finset.univ) (w := ![α, β, γ, 1 - (α + β + γ)]) (z := ![a, b, c, 0])
    (by intro i _; fin_cases i <;> simp <;> first | positivity | linarith)
    (by simp [Fin.sum_univ_four])
    (by intro i _; fin_cases i <;> simpa)
  rw [hx]
  simpa [Fin.sum_univ_four] using this

theorem edge_nonneg {f g : F} {m : Z5} (hm : m.pos = true) {a b : ZV} (h : edgeOK f g m a b = true) {x : ℝ³}
    (hx : dotR (nR g) x ≤ dotR (nR f) x) : 0 ≤ dotR (crossR (rv a) (rv b)) x := by
  have h1 := eq_of_veq h
  have h2 : dotR (crossR (rv a) (rv b)) x = m.val * (dotR (nR f) x - dotR (nR g) x) := by
    rw [← rv_crossZ, h1]
    simp only [dotR, rv, nR, val_mul, val_sub]
    ring
  rw [h2]
  exact mul_nonneg (val_pos hm).le (by linarith)

theorem neg_mem {x : ℝ³} (hx : x ∈ deltoidalHexecontahedron) : -x ∈ deltoidalHexecontahedron := by
  obtain ⟨g, s, k, rfl⟩ := hx
  refine ⟨g, s.rev, k, ?_⟩
  have hs : ∀ (s : Fin 8) (i : Fin 3), signOf s.rev i = !signOf s i := by decide
  ext i
  simp only [mcPoint, hs, PiLp.neg_apply]
  cases signOf s (i + k) <;> simp

theorem zero_mem_hull : (0 : ℝ³) ∈ convexHull ℝ deltoidalHexecontahedron := by
  have h1 : mcPoint 0 0 0 ∈ deltoidalHexecontahedron := ⟨0, 0, 0, rfl⟩
  have := (convex_convexHull ℝ deltoidalHexecontahedron) (subset_convexHull ℝ _ h1)
    (subset_convexHull ℝ _ (neg_mem h1)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simpa using this

/-- A point that satisfies the 60 facet inequalities is in the solid. -/
theorem mem_hull_of_facets {x : ℝ³} (hx : ∀ f, dotR (nR f) x ≤ h) :
    x ∈ convexHull ℝ deltoidalHexecontahedron := by
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : F => dotR (nR f) x
  have hrow := List.all_eq_true.mp rows_ok f (mem_allF f)
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, e1⟩, e2⟩, e3⟩, e4⟩, d1⟩, d2⟩ := hrow
  let S : Set ℝ³ := {y | (1 / 132 : ℝ) • y ∈ convexHull ℝ deltoidalHexecontahedron}
  have hS : Convex ℝ S :=
    (convex_convexHull ℝ deltoidalHexecontahedron).linear_preimage ((1 / 132 : ℝ) • LinearMap.id)
  have hv : ∀ t, rv (vZ t) ∈ S := fun t => by
    simp only [S, Set.mem_ofPred_eq, rv_vZ, smul_smul]
    norm_num
    exact subset_convexHull ℝ _ ⟨_, _, _, rfl⟩
  have hn : ∀ {t}, dotZ (nZ f) (vZ t) = hZ → dotR (nR f) (rv (vZ t)) = 132 * h := fun ht => by
    rw [nR, ← val_dotZ, ht, val_hZ]
  have hy : ∀ g, dotR (nR g) ((132 : ℝ) • x) ≤ dotR (nR f) ((132 : ℝ) • x) := fun g => by
    rw [dotR_smul, dotR_smul]; linarith [hf g]
  have hyf : dotR (nR f) ((132 : ℝ) • x) ≤ 132 * h := by rw [dotR_smul]; linarith [hx f]
  have h0 : (0 : ℝ³) ∈ S := by simpa [S] using zero_mem_hull
  have hk : 0 < 132 * h := by linarith [h_pos]
  have m1 : (⟨3630, 3630⟩ : Z5).pos = true := by decide
  have m2 : (⟨990, 2970⟩ : Z5).pos = true := by decide
  have d1' := val_pos d1
  have d2' := val_pos d2
  rw [val_dotZ, rv_crossZ] at d1' d2'
  have key : (132 : ℝ) • x ∈ S := by
    rcases le_total 0 (dotR (crossR (rv (vZ (corner f 2))) (rv (vZ (corner f 0)))) ((132 : ℝ) • x)) with hm | hm
    · exact mem_of_cone hS hk h0 (hv _) (hv _) (hv _) (hn ha) (hn hb) (hn hc) hyf d1'
        (edge_nonneg m2 e2 (hy _)) hm (edge_nonneg m1 e1 (hy _))
    · refine mem_of_cone hS hk h0 (hv _) (hv _) (hv _) (hn ha) (hn hc) (hn hd) hyf d2'
        (edge_nonneg m2 e3 (hy _)) (edge_nonneg m1 e4 (hy _)) ?_
      have : ∀ a b x : ℝ³, dotR (crossR a b) x = -dotR (crossR b a) x := by
        intro a b x; simp [dotR, crossR]; ring
      rw [this]; linarith
  simpa [S, smul_smul] using key

/-! ### The family -/

/-- The move of the vertex `t`. -/
noncomputable def move (t : T) : ℝ³ := (1 / 132 : ℝ) • rv (dZ t)

/-- The vertex `t` at the parameter `s`. -/
noncomputable def pt (s : ℝ) (t : T) : ℝ³ := mcPoint t.1 t.2.1 t.2.2 + s • move t

/-- The solid at the parameter `s`. -/
noncomputable def W (s : ℝ) : Finset ℝ³ := Finset.univ.image (pt s)

theorem mem_W {s : ℝ} {x : ℝ³} : x ∈ W s ↔ ∃ t, pt s t = x := by simp [W]

theorem mcPoint_eq (t : T) : mcPoint t.1 t.2.1 t.2.2 = (1 / 132 : ℝ) • rv (vZ t) := by
  rw [rv_vZ, smul_smul]; norm_num

theorem continuous_pt (t : T) : Continuous fun s => pt s t := by unfold pt; fun_prop

theorem exists_rep (t : T) : ∃ r ∈ R, ∀ s, pt s r = pt s t := by
  have h1 := List.any_eq_true.mp (List.all_eq_true.mp reps_ok t (mem_allT t))
  obtain ⟨r, hr, h2⟩ := h1
  simp only [Bool.and_eq_true] at h2
  exact ⟨r, hr, fun s => by simp only [pt, mcPoint_eq, move, eq_of_veq h2.1, eq_of_veq h2.2]⟩

theorem dot_pt (f : F) (t : T) (s : ℝ) :
    dotR (nR f) (pt s t) = ((dotZ (nZ f) (vZ t)).val + s * (dotZ (nZ f) (dZ t)).val) / 132 := by
  simp only [pt, mcPoint_eq, move, dotR_add, dotR_smul, val_dotZ, nR]; ring

theorem dot_pt_of_tight {f : F} {t : T} (h1 : dotZ (nZ f) (vZ t) = hZ)
    (h2 : dotZ (nZ f) (dZ t) = ⟨132 * eta f, 0⟩) (s : ℝ) : dotR (nR f) (pt s t) = h + s * eta f := by
  rw [dot_pt, h1, h2, val_hZ]; simp [val]; ring

/-- For small `s` all points of the solid satisfy the moved facet inequalities. -/
theorem eventually_side : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ f, ∀ x ∈ W s, dotR (nR f) x ≤ h + s * eta f := by
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (f : F) (t : T), t ∈ R → dotR (nR f) (pt s t) ≤ h + s * eta f := by
    refine eventually_all.mpr fun f => eventually_all.mpr fun t => ?_
    by_cases ht : t ∈ R
    swap
    · exact Eventually.of_forall fun _ h => absurd h ht
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp sides_ok f (mem_allF f)) t ht
    simp only [sideOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact Eventually.of_forall fun s _ => (dot_pt_of_tight h1.1 h1.2 s).le
    · have h2 := val_pos h1
      rw [val_sub, val_hZ] at h2
      have h3 : dotR (nR f) (pt 0 t) < h + 0 * eta f := by rw [dot_pt]; linarith
      have h4 := ((continuous_dotR (nR f)).comp (continuous_pt t)).continuousAt.eventually_lt
        (g := fun s => h + s * (eta f : ℝ)) (x₀ := 0) (by fun_prop) h3
      exact h4.mono fun s hs _ => le_of_lt hs
  refine key.mono fun s hs f x hx => ?_
  obtain ⟨t, rfl⟩ := mem_W.mp hx
  obtain ⟨r, hr, h1⟩ := exists_rep t
  exact h1 s ▸ hs f r hr

def negT (t : T) : T := (t.1, t.2.1.rev, t.2.2)
def negF (f : F) : F := (f.1, f.2.1.rev, f.2.2)

theorem signOf_rev : ∀ (s : Fin 8) (i : Fin 3), signOf s.rev i = !signOf s i := by decide

theorem nR_neg (f : F) : nR (negF f) = -nR f := by
  ext i
  simp only [nR, rv, nZ, negF, signOf_rev, val_flip, PiLp.neg_apply]
  cases signOf f.2.1 (i + f.2.2) <;> simp

theorem eta_neg (f : F) : eta (negF f) = -eta f := by
  simp only [eta, negF, signOf_rev]
  split_ifs <;> simp_all

theorem dotR_neg (a b : ℝ³) : dotR (-a) b = -dotR a b := by simp [dotR]; ring

theorem pt_sub_pt_neg (s : ℝ) (t : T) : pt s t - pt s (negT t) = (2 : ℝ) • mcPoint t.1 t.2.1 t.2.2 := by
  have h1 : dZ (negT t) = dZ t := by funext i; simp [dZ, negT, signOf_rev]
  have h2 : mcPoint t.1 t.2.1.rev t.2.2 = -mcPoint t.1 t.2.1 t.2.2 := by
    ext i
    simp only [mcPoint, signOf_rev, PiLp.neg_apply]
    cases signOf t.2.1 (i + t.2.2) <;> simp
  simp only [pt, move, h1]
  simp only [negT, h2]
  module

/-- Twice the deltoidal hexecontahedron. -/
noncomputable def twice : Finset ℝ³ := mcCooey.image fun x => (2 : ℝ) • x

theorem coe_mcCooey : (mcCooey : Set ℝ³) = deltoidalHexecontahedron := by
  ext v; simp [mcCooey, deltoidalHexecontahedron, eq_comm]

theorem isDeltoidalHexecontahedron_twice : IsDeltoidalHexecontahedron twice := by
  refine ⟨0, 2, 1, two_pos, one_mem _, ?_⟩
  simp [twice, coe_mcCooey]

/-- The difference body of `W s` is twice the deltoidal hexecontahedron. -/
theorem hull_differences {s : ℝ} (hs : ∀ f, ∀ x ∈ W s, dotR (nR f) x ≤ h + s * eta f) :
    convexHull ℝ (twice : Set ℝ³) = convexHull ℝ {x | ∃ a ∈ W s, ∃ b ∈ W s, x = a - b} := by
  apply subset_antisymm
  · refine convexHull_mono ?_
    rw [twice, Finset.coe_image, coe_mcCooey]
    rintro _ ⟨_, ⟨g, σ, k, rfl⟩, rfl⟩
    exact ⟨pt s (g, σ, k), mem_W.mpr ⟨_, rfl⟩, pt s (negT (g, σ, k)), mem_W.mpr ⟨_, rfl⟩,
      (pt_sub_pt_neg s (g, σ, k)).symm⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 : (1 / 2 : ℝ) • (a - b) ∈ convexHull ℝ deltoidalHexecontahedron := by
      refine mem_hull_of_facets fun f => ?_
      have h2 := hs f a ha
      have h3 := hs (negF f) b hb
      rw [nR_neg, dotR_neg, eta_neg] at h3
      push_cast at h3
      rw [dotR_smul, dotR_sub]
      linarith
    have h2 : (twice : Set ℝ³) = (2 : ℝ) • deltoidalHexecontahedron := by
      rw [twice, Finset.coe_image, coe_mcCooey]; rfl
    rw [h2, convexHull_smul]
    exact ⟨_, h1, by simp [smul_smul]⟩

/-- For small `s` the 62 points stay in convex position: `v` is the highest vertex in the direction `v`. -/
theorem eventually_sharp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t t' : T, t ∈ R → t' ∈ R → t ≠ t' →
    dotR (rv (vZ t)) (pt s t') < dotR (rv (vZ t)) (pt s t) := by
  refine eventually_all.mpr fun t => eventually_all.mpr fun t' => ?_
  by_cases h1 : t ∈ R ∧ t' ∈ R ∧ t ≠ t'
  swap
  · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ h1
  obtain ⟨ht, ht', hne⟩ := h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp sharp_ok t ht) t' ht'
  simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or] at h2
  have h3 := val_pos h2
  rw [val_sub, val_dotZ, val_dotZ] at h3
  have h4 : dotR (rv (vZ t)) (pt 0 t') < dotR (rv (vZ t)) (pt 0 t) := by
    simp only [pt, mcPoint_eq, dotR_smul, dotR_add]; linarith
  have h5 := ((continuous_dotR (rv (vZ t))).comp (continuous_pt t')).continuousAt.eventually_lt
    ((continuous_dotR (rv (vZ t))).comp (continuous_pt t)).continuousAt h4
  exact h5.mono fun s hs _ _ _ => hs

theorem card_and_convexIndependent {s : ℝ} (hs : ∀ t t' : T, t ∈ R → t' ∈ R → t ≠ t' →
      dotR (rv (vZ t)) (pt s t') < dotR (rv (vZ t)) (pt s t)) :
    (W s).card = 62 ∧ ConvexIndependent ℝ ((↑) : W s → ℝ³) := by
  have hW : W s = R.toFinset.image (pt s) := by
    ext x
    simp only [mem_W, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨r, hr, h1⟩ := exists_rep t
      exact ⟨r, hr, h1 s⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  constructor
  · rw [hW, Finset.card_image_of_injOn, card_R]
    intro t ht t' ht' he
    by_contra hne
    have := hs t t' (by simpa using ht) (by simpa using ht') hne
    rw [show pt s t = pt s t' from he] at this
    exact lt_irrefl _ this
  · refine (convexIndependent_set_iff_notMem_convexHull_sdiff (s := (W s : Set ℝ³))).mpr fun x hx hmem => ?_
    rw [Finset.mem_coe, hW, Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hconv : Convex ℝ {y : ℝ³ | dotR (rv (vZ t)) y < dotR (rv (vZ t)) (pt s t)} := by
      refine convex_halfSpace_lt (f := dotR (rv (vZ t))) ⟨dotR_add _, fun c x => ?_⟩ _
      exact dotR_smul _ _ _
    refine absurd (convexHull_min ?_ hconv hmem) (lt_irrefl (dotR (rv (vZ t)) (pt s t)))
    rintro y ⟨hy, hne⟩
    rw [Finset.mem_coe, hW, Finset.mem_image] at hy
    obtain ⟨t', ht', rfl⟩ := hy
    exact hs t t' (by simpa using ht) (by simpa using ht') fun he => hne (he ▸ rfl)

/-- For small `s ≠ 0` the solid has no center of symmetry, so it is not a deltoidal hexecontahedron. -/
theorem not_isDeltoidalHexecontahedron {s : ℝ} (h0 : s ≠ 0)
    (hs : ∀ f, ∀ x ∈ W s, dotR (nR f) x ≤ h + s * eta f) : ¬ IsDeltoidalHexecontahedron (W s) := by
  rintro ⟨c, σ, M, -, -, hW⟩
  have hsym : ∀ x ∈ W s, (2 : ℝ) • c - x ∈ W s := by
    intro x hx
    rw [← Finset.mem_coe, hW] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨-y, neg_mem hy, ?_⟩
    simp only [map_neg]
    module
  have h1 : ∀ f, s * eta f ≤ dotR (nR f) c := by
    intro f
    have hrow := List.all_eq_true.mp rows_ok f (mem_allF f)
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
    have ha := hrow.1.1.1.1.1.1.1.1.1
    obtain ⟨r, hr, h1⟩ := exists_rep (corner f 0)
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp sides_ok f (mem_allF f)) r hr
    have h3 : dotR (nR f) (pt 0 r) = h := by
      rw [h1, dot_pt, ha, val_hZ]; ring
    simp only [sideOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · have h4 := hs (negF f) _ (hsym _ (mem_W.mpr ⟨r, rfl⟩))
      rw [nR_neg, dotR_neg, eta_neg, dotR_sub, dotR_smul, dot_pt_of_tight h2.1 h2.2] at h4
      push_cast at h4
      linarith
    · have h4 := val_pos h2
      rw [val_sub, val_hZ] at h4
      rw [dot_pt] at h3
      linarith
  have h2 : ∀ f, dotR (nR f) c = s * eta f := by
    intro f
    refine le_antisymm ?_ (h1 f)
    have := h1 (negF f)
    rw [nR_neg, dotR_neg, eta_neg] at this
    push_cast at this
    linarith
  have a0 := h2 (0, 0, 0)
  have a1 := h2 (0, 1, 0)
  have a2 := h2 (0, 2, 0)
  have a3 := h2 (0, 0, 1)
  have b1 : Nat.testBit 2 1 = true := by decide
  have b2 : Nat.testBit 1 2 = false := by decide
  have b3 : Nat.testBit 2 2 = false := by decide
  have b4 : Nat.testBit 1 1 = false := by decide
  have b5 : (1 : Fin 3) + 1 = 2 := rfl
  have b6 : (2 : Fin 3) + 1 = 0 := rfl
  simp [dotR, nR, rv, nZ, normZ, eta, signOf, flip, neg, val, b1, b2, b3, b4, b5, b6] at a0 a1 a2 a3
  have c0 : c 0 = 0 := by linarith
  have c1 : c 1 = 0 := by linarith
  have c2 : c 2 = 0 := by
    rw [c0, c1] at a0
    have h6 : (4 + 2 * √5) * c 2 = 0 := by linarith
    exact (mul_eq_zero.mp h6).resolve_left (by positivity)
  rw [c0, c1, c2] at a3
  apply h0
  linarith

/-- **Noperts close to the deltoidal hexecontahedron.**  If the certificate data of the deltoidal
hexecontahedron `C` is valid (see `CertificatesValid`), then for every `ε > 0` there is a nopert with 62
vertices that is not similar to `C`, and such that every vertex is within `ε` of a vertex of `C`, and every
vertex of `C` is within `ε` of one of its vertices.

Why: `C` can be changed so that its difference body stays the same, up to a factor 2.  A solid whose
difference body is a nopert is a nopert. -/
theorem exists_nopert_near_of_certificatesValid (hC : CertificatesValid) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Finset ℝ³, V.card = 62 ∧ ConvexIndependent ℝ ((↑) : V → ℝ³) ∧
      (∀ x ∈ V, ∃ v ∈ mcCooey, dist x v < ε) ∧ (∀ v ∈ mcCooey, ∃ x ∈ V, dist x v < ε) ∧
      IsNopert V ∧ ¬ IsDeltoidalHexecontahedron V := by
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t : T, dist (pt s t) (mcPoint t.1 t.2.1 t.2.2) < ε := by
    refine eventually_all.mpr fun t => ?_
    have h1 : Tendsto (fun s => dist (pt s t) (mcPoint t.1 t.2.1 t.2.2)) (𝓝 0) (𝓝 0) := by
      have := ((continuous_pt t).dist (continuous_const (y := mcPoint t.1 t.2.1 t.2.2))).tendsto 0
      simpa [pt] using this
    exact h1.eventually (gt_mem_nhds hε)
  have h1 := ((hnear.and (eventually_side.and eventually_sharp)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin
  obtain ⟨s, ⟨hn, hside, hsharp⟩, h0⟩ := h1.exists
  have h2 := card_and_convexIndependent hsharp
  refine ⟨W s, h2.1, h2.2, ?_, ?_, ?_, not_isDeltoidalHexecontahedron h0 hside⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := mem_W.mp hx
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t), hn t⟩
  · intro v hv
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨_, mem_W.mpr ⟨t, rfl⟩, hn t⟩
  · exact MinimalityExtra.isNopert_of_differences (hull_differences hside)
      (isNopert_of_certificatesValid hC twice isDeltoidalHexecontahedron_twice)

end DeltoidalHexecontahedron.Deformation

end
