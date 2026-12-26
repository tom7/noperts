module

public import MinimalityExtra.TriakisTetrahedronWall
import Mathlib.Tactic

/-!
# Triakis tetrahedra that are not locally Rupert

Let `P_a` be the hull of the points `p = (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` and `-a p`. For `1/2 < a ≤ 1/√3` this solid is not locally Rupert
(`not_isLocallyRupert_of_mem`). By `Wall.not_isLocallyRupert_of_views` it is enough to show that the views `(x,y,z)` with `0 ≤ z ≤ y ≤ x` and
`(1 - a) (x - y) ≤ 2 a z`, other than `(1,1,0)`, are rigid to first order. These views are the cone over the triangle with the corners
`M = (1,1,0)`, `E = (1+a, 1-a, 1-a)` and `O = (1,1,1)`.

* At `O` and at `E` the forces are written down by hand (`rigidAt_O`, `rigidAt_E`). At `E` the vertices `0` and `5` have the same shadow, so one of
  the two does not move outward, and there are two systems of forces in balance.
* The rest of the triangle is cut into seven triangles, whose corners are polynomials in `a`. On each of them the forces are
  `(D (u × g)) × u`, where `u` is the view, `D` is a symmetric matrix, and `g` runs over the vectors `gvec` of the vertices. Such forces are always in
  balance. The entries of `D` are polynomials in `a`, and linear in `u` (`Cell`). That each vertex is the only extreme one in the direction of its force is a
  system of inequalities between polynomials in `a` and in the barycentric coordinates of the view. `Cell.check` verifies them: all coefficients in the
  barycentric coordinates are polynomials in `a` that have nonnegative Bernstein coefficients on `[1/2, 41/71]`, or that are such a polynomial times
  `1 - 3 a²`. A coefficient that has to be positive is of the first kind, so the end point `a = 1/√3` is included. The test takes the two tests for signs as an argument (`SignTest`), so that it can be used for other sets of numbers `a`.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace Matrix

namespace TriakisTetrahedron

open MinimalityExtra

/-! ### Polynomials in one variable -/

/-- The value at `a` of the polynomial with the given coefficients. -/
noncomputable def ev (a : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: p => c + a * ev a p

/-- The sum of two polynomials. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | c :: p, [] => c :: p
  | c :: p, d :: q => (c + d) :: padd p q

/-- A multiple of a polynomial. -/
def psmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: p => (c * d) :: psmul c p

/-- The product of two polynomials. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => padd (psmul c q) (0 :: pmul p q)

/-- The difference of two polynomials. -/
def psub (p q : List ℤ) : List ℤ := padd p (psmul (-1) q)

theorem ev_padd (a : ℝ) (p q : List ℤ) : ev a (padd p q) = ev a p + ev a q := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons c p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons d q => simp only [padd, ev, ih]; push_cast; ring

theorem ev_psmul (a : ℝ) (c : ℤ) (p : List ℤ) : ev a (psmul c p) = c * ev a p := by
  induction p with
  | nil => simp [psmul, ev]
  | cons d p ih => simp only [psmul, ev, ih]; push_cast; ring

theorem ev_pmul (a : ℝ) (p q : List ℤ) : ev a (pmul p q) = ev a p * ev a q := by
  induction p with
  | nil => simp [pmul, ev]
  | cons c p ih => simp only [pmul, ev, ev_padd, ev_psmul, ih]; push_cast; ring

theorem ev_psub (a : ℝ) (p q : List ℤ) : ev a (psub p q) = ev a p - ev a q := by
  simp only [psub, ev_padd, ev_psmul]; push_cast; ring

/-- With `a = (71 + 82 s) / (142 (1 + s))`, the first polynomial in `s` is the given one times the second, which is `(142 (1 + s)) ^ n`. -/
def bern : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: p => (padd (psmul c (pmul [142, 142] (bern p).2)) (pmul [71, 82] (bern p).1), pmul [142, 142] (bern p).2)

theorem ev_bern {a s : ℝ} (hs : 0 < s) (h : a * (142 * (1 + s)) = 71 + 82 * s) (p : List ℤ) :
    0 < ev s (bern p).2 ∧ ev s (bern p).1 = ev s (bern p).2 * ev a p := by
  induction p with
  | nil => simp [bern, ev]
  | cons c p ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ev s [142, 142] = 142 * (1 + s) := by simp [ev]; ring
    have e' : ev s [71, 82] = a * (142 * (1 + s)) := by rw [h]; simp [ev]; ring
    simp only [bern, ev_padd, ev_psmul, ev_pmul, e, e', h2]
    exact ⟨by positivity, by simp only [ev]; ring⟩

/-- All coefficients are nonnegative. -/
def allNonneg (p : List ℤ) : Bool := p.all fun c => decide (0 ≤ c)

/-- Some coefficient is positive. -/
def anyPos (p : List ℤ) : Bool := p.any fun c => decide (0 < c)

theorem ev_nonneg {s : ℝ} (hs : 0 < s) {p : List ℤ} (h : allNonneg p = true) : 0 ≤ ev s p := by
  induction p with
  | nil => simp [ev]
  | cons c p ih =>
    simp only [allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    have := ih h.2
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1
    simp only [ev]; positivity

theorem ev_pos_of {s : ℝ} (hs : 0 < s) {p : List ℤ} (h : allNonneg p = true) (h' : anyPos p = true) : 0 < ev s p := by
  induction p with
  | nil => simp [anyPos] at h'
  | cons c p ih =>
    have h0 := h
    simp only [allNonneg, anyPos, List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h h' ih
    have hp : 0 ≤ ev s p := ev_nonneg hs h.2
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1
    simp only [ev]
    rcases h' with h' | h'
    · have : (0 : ℝ) < c := by exact_mod_cast h'
      positivity
    · have := ih h.2 h'
      positivity

/-- The quotient by `1 - 3 a²`, if the division is exact. The arguments `x`, `y` are the last two coefficients of the quotient. -/
def divw (x y : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => (c + 3 * y) :: divw (c + 3 * y) x p

/-- The polynomial is the zero polynomial. -/
def isZero (p : List ℤ) : Bool := p.all fun c => decide (c = 0)

theorem ev_isZero (a : ℝ) {p : List ℤ} (h : isZero p = true) : ev a p = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    simp [ev, h.1, ih h.2]

/-- The polynomial is `1 - 3 a²` times the polynomial `divw 0 0 p`. -/
def divides (p : List ℤ) : Bool := isZero (psub p (pmul [1, 0, -3] (divw 0 0 p)))

/-- A test for `0 ≤ p(a)`. -/
def nonnegOn (p : List ℤ) : Bool := allNonneg (bern p).1 || (divides p && allNonneg (bern (divw 0 0 p)).1)

/-- A test for `0 < p(a)`. -/
def posOn (p : List ℤ) : Bool :=
  allNonneg (bern p).1 && anyPos (bern p).1

theorem exists_param {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 ≤ 1) : ∃ s : ℝ, 0 < s ∧ a * (142 * (1 + s)) = 71 + 82 * s := by
  have h2 : 0 < 82 - 142 * a := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d = 82 - 142 * a := ⟨_, rfl⟩
  rw [← hd] at h2
  refine ⟨(142 * a - 71) / d, div_pos (by linarith) h2, ?_⟩
  field_simp; rw [hd]; ring

theorem ev_divides {a : ℝ} {p : List ℤ} (h : divides p = true) : ev a p = (1 - 3 * a ^ 2) * ev a (divw 0 0 p) := by
  have := ev_isZero a h
  rw [ev_psub, ev_pmul] at this
  have e : ev a [1, 0, -3] = 1 - 3 * a ^ 2 := by simp [ev]; ring
  rw [e] at this; linarith

theorem nonneg_of_nonnegOn {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 ≤ 1) {p : List ℤ} (h : nonnegOn p = true) : 0 ≤ ev a p := by
  obtain ⟨s, hs, e⟩ := exists_param h0 h1
  have key : ∀ q, allNonneg (bern q).1 = true → 0 ≤ ev a q := by
    intro q hq
    obtain ⟨g1, g2⟩ := ev_bern hs e q
    have := ev_nonneg hs hq
    rw [g2] at this
    exact nonneg_of_mul_nonneg_right this g1
  simp only [nonnegOn, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, h'⟩
  · exact key _ h
  · rw [ev_divides h]; exact mul_nonneg (by linarith) (key _ h')

theorem pos_of_posOn {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 ≤ 1) {p : List ℤ} (h : posOn p = true) : 0 < ev a p := by
  obtain ⟨s, hs, e⟩ := exists_param h0 h1
  have key : ∀ q, allNonneg (bern q).1 = true → anyPos (bern q).1 = true → 0 < ev a q := by
    intro q hq hq'
    obtain ⟨g1, g2⟩ := ev_bern hs e q
    have := ev_pos_of hs hq hq'
    rw [g2] at this
    exact pos_of_mul_pos_right this g1.le
  simp only [posOn, Bool.and_eq_true] at h
  exact key _ h.1 h.2

/-- Two tests for polynomials. -/
structure SignTest where
  nonneg : List ℤ → Bool
  pos : List ℤ → Bool

/-- The tests imply that the value at `a` is nonnegative, or positive. -/
def SignTest.Sound (T : SignTest) (a : ℝ) : Prop := (∀ p, T.nonneg p = true → 0 ≤ ev a p) ∧ ∀ p, T.pos p = true → 0 < ev a p

/-- The tests for all `a` with `1/2 < a ≤ 1/√3`. -/
def between : SignTest := ⟨nonnegOn, posOn⟩

theorem between_sound {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 ≤ 1) : between.Sound a :=
  ⟨fun _ h => nonneg_of_nonnegOn h0 h1 h, fun _ h => pos_of_posOn h0 h1 h⟩

/-! ### Forces from symmetric matrices -/

/-- A vector whose coordinates are polynomials in `a`. -/
structure PVec where
  x : List ℤ
  y : List ℤ
  z : List ℤ

/-- A symmetric matrix whose entries are polynomials in `a`: the diagonal, and then the entries `xy`, `xz`, `yz`. -/
structure PSym where
  xx : List ℤ
  yy : List ℤ
  zz : List ℤ
  xy : List ℤ
  xz : List ℤ
  yz : List ℤ

/-- The value of a vector at `a`. -/
noncomputable def PVec.ev (a : ℝ) (v : PVec) : ℝ³ := !₂[TriakisTetrahedron.ev a v.x, TriakisTetrahedron.ev a v.y, TriakisTetrahedron.ev a v.z]

/-- The cross product. -/
def PVec.cross (v w : PVec) : PVec :=
  ⟨psub (pmul v.y w.z) (pmul v.z w.y), psub (pmul v.z w.x) (pmul v.x w.z), psub (pmul v.x w.y) (pmul v.y w.x)⟩

/-- The difference. -/
def PVec.sub (v w : PVec) : PVec := ⟨psub v.x w.x, psub v.y w.y, psub v.z w.z⟩

/-- The bilinear form of a symmetric matrix. -/
def PSym.form (D : PSym) (v w : PVec) : List ℤ :=
  padd (pmul (padd (pmul D.xx v.x) (padd (pmul D.xy v.y) (pmul D.xz v.z))) w.x)
    (padd (pmul (padd (pmul D.xy v.x) (padd (pmul D.yy v.y) (pmul D.yz v.z))) w.y)
      (pmul (padd (pmul D.xz v.x) (padd (pmul D.yz v.y) (pmul D.zz v.z))) w.z))

/-- The vertices. -/
def vert : Fin 8 → PVec
  | 0 => ⟨[1], [1], [1]⟩
  | 1 => ⟨[1], [-1], [-1]⟩
  | 2 => ⟨[-1], [1], [-1]⟩
  | 3 => ⟨[-1], [-1], [1]⟩
  | 4 => ⟨[0, -1], [0, -1], [0, -1]⟩
  | 5 => ⟨[0, -1], [0, 1], [0, 1]⟩
  | 6 => ⟨[0, 1], [0, -1], [0, 1]⟩
  | 7 => ⟨[0, 1], [0, 1], [0, -1]⟩

theorem solid_eq (a : ℝ) (i : Fin 8) : solid a i = (vert i).ev a := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [solid, vert, PVec.ev, ev]

/-- The gradients of the barycentric coordinates of the tetrahedron `1, 2, 3, 5` (for `true`) or `1, 2, 3, 6` (for `false`), times a common factor. -/
def gvec : Bool → Fin 8 → PVec
  | true, 1 => ⟨[0, 2], [-1, 1], [-1, 1]⟩
  | true, 2 => ⟨[-1, -1], [], [-1, -1]⟩
  | true, 3 => ⟨[-1, -1], [-1, -1], []⟩
  | true, 5 => ⟨[2], [2], [2]⟩
  | false, 1 => ⟨[], [-1, -1], [-1, -1]⟩
  | false, 2 => ⟨[-1, 1], [0, 2], [-1, 1]⟩
  | false, 3 => ⟨[-1, -1], [-1, -1], []⟩
  | false, 6 => ⟨[2], [2], [2]⟩
  | _, _ => ⟨[], [], []⟩

/-- The product of a symmetric matrix and a vector. -/
noncomputable def smv (A B C D E F : ℝ) (v : ℝ³) : ℝ³ := !₂[A * v 0 + D * v 1 + E * v 2, D * v 0 + B * v 1 + F * v 2, E * v 0 + F * v 1 + C * v 2]

/-- The force `(D (u × g)) × u`. -/
noncomputable def fce (A B C D E F : ℝ) (u g : ℝ³) : ℝ³ := cross (smv A B C D E F (cross u g)) u

theorem fce_orth (A B C D E F : ℝ) (u g : ℝ³) : ⟪fce A B C D E F u g, u⟫ = 0 := by
  simp only [Robust.inner3]; simp [fce, cross]; ring

theorem fce_zero (A B C D E F : ℝ) (u : ℝ³) : fce A B C D E F u 0 = 0 := by
  ext k; fin_cases k <;> simp [fce, smv, cross]

/-- The forces are in balance. -/
theorem fce_sum_true (a A B C D E F : ℝ) (u : ℝ³) :
    ∑ i ∈ ({1, 2, 3, 5} : Finset (Fin 8)), fce A B C D E F u ((gvec true i).ev a) = 0 := by
  ext k; fin_cases k <;> simp [fce, smv, cross, gvec, PVec.ev, ev] <;> ring

theorem fce_torque_true (a A B C D E F : ℝ) (u : ℝ³) :
    ∑ i ∈ ({1, 2, 3, 5} : Finset (Fin 8)), cross (solid a i) (fce A B C D E F u ((gvec true i).ev a)) = 0 := by
  ext k; fin_cases k <;> simp [fce, smv, cross, gvec, PVec.ev, ev, solid] <;> ring

theorem fce_sum_false (a A B C D E F : ℝ) (u : ℝ³) :
    ∑ i ∈ ({1, 2, 3, 6} : Finset (Fin 8)), fce A B C D E F u ((gvec false i).ev a) = 0 := by
  ext k; fin_cases k <;> simp [fce, smv, cross, gvec, PVec.ev, ev] <;> ring

theorem fce_torque_false (a A B C D E F : ℝ) (u : ℝ³) :
    ∑ i ∈ ({1, 2, 3, 6} : Finset (Fin 8)), cross (solid a i) (fce A B C D E F u ((gvec false i).ev a)) = 0 := by
  ext k; fin_cases k <;> simp [fce, smv, cross, gvec, PVec.ev, ev, solid] <;> ring

/-! ### Triangles of views -/

/-- A triangle of views with corners `v0`, `v1`, `v2`, and matrices at the corners: `d0`, `d1`, `d2` for the tetrahedron `1, 2, 3, 5` and, if `two`, also
`e0`, `e1`, `e2` for the tetrahedron `1, 2, 3, 6`. The corners with the mark `s0`, `s1`, `s2` themselves are left out. The mark
`s12` leaves out the whole side `v1 v2`. -/
structure Cell where
  two : Bool
  v0 : PVec
  v1 : PVec
  v2 : PVec
  s0 : Bool
  s1 : Bool
  s2 : Bool
  s12 : Bool
  d0 : PSym
  d1 : PSym
  d2 : PSym
  e0 : PSym
  e1 : PSym
  e2 : PSym

/-- The coefficient of a product of three barycentric coordinates, one for each argument. -/
def Cell.term (C : Cell) (i j : Fin 8) (v w : PVec) (d e : PSym) : List ℤ :=
  padd (d.form (v.cross (gvec true i)) (w.cross ((vert i).sub (vert j))))
    (cond C.two (e.form (v.cross (gvec false i)) (w.cross ((vert i).sub (vert j)))) [])

/-- The test for ten coefficients of a cubic form: it is positive on the triangle, except at the marked corners and on the marked side. -/
def cubicOK (T : SignTest) (s0 s1 s2 s12 : Bool) (a0 a1 a2 b01 b10 b02 b20 b12 b21 c : List ℤ) : Bool :=
  (T.nonneg a0 && T.nonneg a1 && T.nonneg a2 && T.nonneg b01 && T.nonneg b10 && T.nonneg b02 && T.nonneg b20 && T.nonneg b12 && T.nonneg b21 &&
    T.nonneg c) && ((s0 || T.pos a0) && (s1 || s12 || T.pos a1) && (s2 || s12 || T.pos a2) && (T.pos a0 || T.pos a1 || T.pos b01 || T.pos b10) &&
    (T.pos a0 || T.pos a2 || T.pos b02 || T.pos b20) && (s12 || T.pos a1 || T.pos a2 || T.pos b12 || T.pos b21))

/-- The test that vertex `i` is higher than vertex `j` in the direction of the force at `i`. -/
def Cell.row (C : Cell) (T : SignTest) (i j : Fin 8) : Bool :=
  let t := C.term i j
  cubicOK T C.s0 C.s1 C.s2 C.s12 (t C.v0 C.v0 C.d0 C.e0) (t C.v1 C.v1 C.d1 C.e1) (t C.v2 C.v2 C.d2 C.e2)
    (padd (t C.v0 C.v0 C.d1 C.e1) (padd (t C.v0 C.v1 C.d0 C.e0) (t C.v1 C.v0 C.d0 C.e0)))
    (padd (t C.v1 C.v1 C.d0 C.e0) (padd (t C.v0 C.v1 C.d1 C.e1) (t C.v1 C.v0 C.d1 C.e1)))
    (padd (t C.v0 C.v0 C.d2 C.e2) (padd (t C.v0 C.v2 C.d0 C.e0) (t C.v2 C.v0 C.d0 C.e0)))
    (padd (t C.v2 C.v2 C.d0 C.e0) (padd (t C.v0 C.v2 C.d2 C.e2) (t C.v2 C.v0 C.d2 C.e2)))
    (padd (t C.v1 C.v1 C.d2 C.e2) (padd (t C.v1 C.v2 C.d1 C.e1) (t C.v2 C.v1 C.d1 C.e1)))
    (padd (t C.v2 C.v2 C.d1 C.e1) (padd (t C.v1 C.v2 C.d2 C.e2) (t C.v2 C.v1 C.d2 C.e2)))
    (padd (padd (t C.v0 C.v1 C.d2 C.e2) (t C.v1 C.v0 C.d2 C.e2)) (padd (padd (t C.v0 C.v2 C.d1 C.e1) (t C.v2 C.v0 C.d1 C.e1))
      (padd (t C.v1 C.v2 C.d0 C.e0) (t C.v2 C.v1 C.d0 C.e0))))

/-- The test of a triangle. -/
def Cell.Check (C : Cell) (T : SignTest) : Prop := ∀ i : Fin 8, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ (i = 6 ∧ C.two = true)) → ∀ j : Fin 8, j ≠ i → C.row T i j = true

instance (C : Cell) (T : SignTest) : Decidable (C.Check T) := by unfold Cell.Check; infer_instance

theorem cubicOK_pos {a : ℝ} {T : SignTest} (hT : T.Sound a) {s0 s1 s2 s12 : Bool} {a0 a1 a2 b01 b10 b02 b20 b12 b21 c : List ℤ}
    (h : cubicOK T s0 s1 s2 s12 a0 a1 a2 b01 b10 b02 b20 b12 b21 c = true) {l m n : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hne : ¬ (l = 0 ∧ m = 0 ∧ n = 0)) (g0 : s0 = true → ¬ (m = 0 ∧ n = 0)) (g1 : s1 = true → ¬ (l = 0 ∧ n = 0)) (g2 : s2 = true → ¬ (l = 0 ∧ m = 0))
    (g12 : s12 = true → l ≠ 0) :
    0 < l ^ 3 * ev a a0 + m ^ 3 * ev a a1 + n ^ 3 * ev a a2 + l ^ 2 * m * ev a b01 + l * m ^ 2 * ev a b10 + l ^ 2 * n * ev a b02 + l * n ^ 2 * ev a b20 +
      m ^ 2 * n * ev a b12 + m * n ^ 2 * ev a b21 + l * m * n * ev a c := by
  simp only [cubicOK, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, ⟨⟨⟨⟨p0, p1⟩, p2⟩, p01⟩, p02⟩, p12⟩ := h
  have N : ∀ {p}, T.nonneg p = true → 0 ≤ ev a p := fun h => hT.1 _ h
  have Q : ∀ {p}, T.pos p = true → 0 < ev a p := fun h => hT.2 _ h
  have t0 := mul_nonneg (pow_nonneg hl 3) (N k0)
  have t1 := mul_nonneg (pow_nonneg hm 3) (N k1)
  have t2 := mul_nonneg (pow_nonneg hn 3) (N k2)
  have t3 := mul_nonneg (mul_nonneg (pow_nonneg hl 2) hm) (N k3)
  have t4 := mul_nonneg (mul_nonneg hl (pow_nonneg hm 2)) (N k4)
  have t5 := mul_nonneg (mul_nonneg (pow_nonneg hl 2) hn) (N k5)
  have t6 := mul_nonneg (mul_nonneg hl (pow_nonneg hn 2)) (N k6)
  have t7 := mul_nonneg (mul_nonneg (pow_nonneg hm 2) hn) (N k7)
  have t8 := mul_nonneg (mul_nonneg hm (pow_nonneg hn 2)) (N k8)
  have t9 := mul_nonneg (mul_nonneg (mul_nonneg hl hm) hn) (N k9)
  rcases hl.eq_or_lt with el | el <;> rcases hm.eq_or_lt with em | em <;> rcases hn.eq_or_lt with en | en
  · exact absurd ⟨el.symm, em.symm, en.symm⟩ hne
  · rcases p2 with (p | p) | p
    · exact absurd ⟨el.symm, em.symm⟩ (g2 p)
    · exact absurd el.symm (g12 p)
    · have := mul_pos (pow_pos en 3) (Q p); linarith
  · rcases p1 with (p | p) | p
    · exact absurd ⟨el.symm, en.symm⟩ (g1 p)
    · exact absurd el.symm (g12 p)
    · have := mul_pos (pow_pos em 3) (Q p); linarith
  · rcases p12 with (((p | p) | p) | p) | p
    · exact absurd el.symm (g12 p)
    · have := mul_pos (pow_pos em 3) (Q p); linarith
    · have := mul_pos (pow_pos en 3) (Q p); linarith
    · have := mul_pos (mul_pos (pow_pos em 2) en) (Q p); linarith
    · have := mul_pos (mul_pos em (pow_pos en 2)) (Q p); linarith
  · rcases p0 with p | p
    · exact absurd ⟨em.symm, en.symm⟩ (g0 p)
    · have := mul_pos (pow_pos el 3) (Q p); linarith
  · rcases p02 with ((p | p) | p) | p
    · have := mul_pos (pow_pos el 3) (Q p); linarith
    · have := mul_pos (pow_pos en 3) (Q p); linarith
    · have := mul_pos (mul_pos (pow_pos el 2) en) (Q p); linarith
    · have := mul_pos (mul_pos el (pow_pos en 2)) (Q p); linarith
  all_goals
    rcases p01 with ((p | p) | p) | p
    · have := mul_pos (pow_pos el 3) (Q p); linarith
    · have := mul_pos (pow_pos em 3) (Q p); linarith
    · have := mul_pos (mul_pos (pow_pos el 2) em) (Q p); linarith
    · have := mul_pos (mul_pos el (pow_pos em 2)) (Q p); linarith

/-- The force of a matrix that is a combination of three. -/
noncomputable def fce3 (a l m n : ℝ) (d0 d1 d2 : PSym) (u g : ℝ³) : ℝ³ :=
  fce (l * ev a d0.xx + m * ev a d1.xx + n * ev a d2.xx) (l * ev a d0.yy + m * ev a d1.yy + n * ev a d2.yy)
    (l * ev a d0.zz + m * ev a d1.zz + n * ev a d2.zz) (l * ev a d0.xy + m * ev a d1.xy + n * ev a d2.xy)
    (l * ev a d0.xz + m * ev a d1.xz + n * ev a d2.xz) (l * ev a d0.yz + m * ev a d1.yz + n * ev a d2.yz) u g

/-- The force at a vertex. -/
noncomputable def Cell.force (C : Cell) (a l m n : ℝ) (u : ℝ³) (i : Fin 8) : ℝ³ :=
  fce3 a l m n C.d0 C.d1 C.d2 u ((gvec true i).ev a) + cond C.two (fce3 a l m n C.e0 C.e1 C.e2 u ((gvec false i).ev a)) 0

theorem inner_fce (A B C D E F : ℝ) (u g d : ℝ³) : ⟪fce A B C D E F u g, d⟫ = ⟪smv A B C D E F (cross u g), cross u d⟫ := by
  simp only [Robust.inner3]; simp [fce, cross]; ring

theorem ev_form (a : ℝ) (D : PSym) (v w g d : PVec) : ev a (D.form (v.cross g) (w.cross d)) =
    ⟪smv (ev a D.xx) (ev a D.yy) (ev a D.zz) (ev a D.xy) (ev a D.xz) (ev a D.yz) (cross (v.ev a) (g.ev a)), cross (w.ev a) (d.ev a)⟫ := by
  simp only [Robust.inner3, PSym.form, PVec.cross, ev_padd, ev_pmul, ev_psub]
  simp [smv, cross, PVec.ev]; ring

/-- The form is linear in the matrix and in both views. -/
theorem inner_fce3 (a l m n : ℝ) (d0 d1 d2 : PSym) (v0 v1 v2 g d : PVec) :
    ⟪fce3 a l m n d0 d1 d2 (l • v0.ev a + m • v1.ev a + n • v2.ev a) (g.ev a), d.ev a⟫ =
      ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, ![l, m, n] q * ![l, m, n] r * ![l, m, n] s *
        ev a ((![d0, d1, d2] s).form ((![v0, v1, v2] q).cross g) ((![v0, v1, v2] r).cross d)) := by
  have lin : ∀ (A B C D E F A' B' C' D' E' F' s t : ℝ) (v : ℝ³), smv (s * A + t * A') (s * B + t * B') (s * C + t * C') (s * D + t * D') (s * E + t * E')
      (s * F + t * F') v = s • smv A B C D E F v + t • smv A' B' C' D' E' F' v := by
    intros; ext k; fin_cases k <;> simp [smv] <;> ring
  have lin2 : ∀ (A B C D E F s t : ℝ) (v w : ℝ³), smv A B C D E F (s • v + t • w) = s • smv A B C D E F v + t • smv A B C D E F w := by
    intros; ext k; fin_cases k <;> simp [smv] <;> ring
  have lc : ∀ (s t : ℝ) (v w z : ℝ³), cross (s • v + t • w) z = s • cross v z + t • cross w z := by
    intros; ext k; fin_cases k <;> simp [cross] <;> ring
  have one : ∀ (A B C D E F A' B' C' D' E' F' A'' B'' C'' D'' E'' F'' : ℝ) (v : ℝ³), smv (l * A + m * A' + n * A'') (l * B + m * B' + n * B'')
      (l * C + m * C' + n * C'') (l * D + m * D' + n * D'') (l * E + m * E' + n * E'') (l * F + m * F' + n * F'') v =
      l • smv A B C D E F v + m • smv A' B' C' D' E' F' v + n • smv A'' B'' C'' D'' E'' F'' v := by
    intros; ext k; fin_cases k <;> simp [smv] <;> ring
  have lin2' : ∀ (A B C D E F : ℝ) (v w z : ℝ³), smv A B C D E F (l • v + m • w + n • z) =
      l • smv A B C D E F v + m • smv A B C D E F w + n • smv A B C D E F z := by
    intros; ext k; fin_cases k <;> simp [smv] <;> ring
  have lc' : ∀ (v w z t : ℝ³), cross (l • v + m • w + n • z) t = l • cross v t + m • cross w t + n • cross z t := by
    intros; ext k; fin_cases k <;> simp [cross] <;> ring
  rw [fce3, inner_fce, one, lc', lc', lin2', lin2', lin2']
  simp only [Fin.sum_univ_three, ev_form, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem Cell.force_lt (C : Cell) {T : SignTest} {a : ℝ} (hT : T.Sound a) {i j : Fin 8} (h : C.row T i j = true) {l m n : ℝ} (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hne : ¬ (l = 0 ∧ m = 0 ∧ n = 0)) (g0 : C.s0 = true → ¬ (m = 0 ∧ n = 0)) (g1 : C.s1 = true → ¬ (l = 0 ∧ n = 0))
    (g2 : C.s2 = true → ¬ (l = 0 ∧ m = 0)) (g12 : C.s12 = true → l ≠ 0) :
    ⟪C.force a l m n (l • C.v0.ev a + m • C.v1.ev a + n • C.v2.ev a) i, solid a j⟫ <
      ⟪C.force a l m n (l • C.v0.ev a + m • C.v1.ev a + n • C.v2.ev a) i, solid a i⟫ := by
  have := cubicOK_pos hT h hl hm hn hne g0 g1 g2 g12
  have e : solid a i - solid a j = ((vert i).sub (vert j)).ev a := by
    rw [solid_eq, solid_eq]; ext k; fin_cases k <;> simp [PVec.ev, PVec.sub, ev_psub]
  rw [← sub_pos, ← inner_sub_right, e]
  refine this.trans_eq ?_
  cases h2 : C.two <;>
    simp only [Cell.force, h2, Bool.cond_true, Bool.cond_false, add_zero, inner_add_left, inner_fce3, Cell.term, ev_padd, ev, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

theorem Cell.force_balance_one (C : Cell) (h2 : C.two = false) (a l m n : ℝ) (u : ℝ³) :
    ∑ i ∈ ({1, 2, 3, 5} : Finset (Fin 8)), C.force a l m n u i = 0 ∧
      ∑ i ∈ ({1, 2, 3, 5} : Finset (Fin 8)), cross (solid a i) (C.force a l m n u i) = 0 := by
  simp only [Cell.force, h2, Bool.cond_false, add_zero]
  exact ⟨fce_sum_true .., fce_torque_true ..⟩

theorem Cell.force_balance_two (C : Cell) (h2 : C.two = true) (a l m n : ℝ) (u : ℝ³) :
    ∑ i ∈ ({1, 2, 3, 5, 6} : Finset (Fin 8)), C.force a l m n u i = 0 ∧
      ∑ i ∈ ({1, 2, 3, 5, 6} : Finset (Fin 8)), cross (solid a i) (C.force a l m n u i) = 0 := by
  have z5 : (gvec false 5).ev a = 0 := by ext k; fin_cases k <;> simp [gvec, PVec.ev, ev]
  have z6 : (gvec true 6).ev a = 0 := by ext k; fin_cases k <;> simp [gvec, PVec.ev, ev]
  have cz : ∀ x : ℝ³, cross x 0 = 0 := by intro x; ext k; fin_cases k <;> simp [cross]
  have crossadd : ∀ x y z : ℝ³, cross x (y + z) = cross x y + cross x z := by
    intro x y z; ext k; fin_cases k <;> simp [cross] <;> ring
  have s1 : ∀ f : Fin 8 → ℝ³, f 6 = 0 → ∑ i ∈ ({1, 2, 3, 5, 6} : Finset (Fin 8)), f i = ∑ i ∈ ({1, 2, 3, 5} : Finset (Fin 8)), f i := by
    intro f hf; simp [hf]
  have s2 : ∀ f : Fin 8 → ℝ³, f 5 = 0 → ∑ i ∈ ({1, 2, 3, 5, 6} : Finset (Fin 8)), f i = ∑ i ∈ ({1, 2, 3, 6} : Finset (Fin 8)), f i := by
    intro f hf; simp [hf]
  simp only [Cell.force, h2, Bool.cond_true, crossadd, sum_add_distrib]
  constructor
  · rw [s1 _ (by simp only [fce3, z6, fce_zero]), s2 _ (by simp only [fce3, z5, fce_zero])]
    simp only [fce3, fce_sum_true, fce_sum_false, add_zero]
  · rw [s1 _ (by simp only [fce3, z6, fce_zero, cz]), s2 _ (by simp only [fce3, z5, fce_zero, cz])]
    simp only [fce3, fce_torque_true, fce_torque_false, add_zero]

/-- A triangle that passes the test consists of rigid views. -/
theorem Cell.rigidAt (C : Cell) {T : SignTest} (hC : C.Check T) {a : ℝ} (hT : T.Sound a) {l m n : ℝ} (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hne : ¬ (l = 0 ∧ m = 0 ∧ n = 0)) (g0 : C.s0 = true → ¬ (m = 0 ∧ n = 0)) (g1 : C.s1 = true → ¬ (l = 0 ∧ n = 0))
    (g2 : C.s2 = true → ¬ (l = 0 ∧ m = 0)) (g12 : C.s12 = true → l ≠ 0) {u : ℝ³} (hu : u = l • C.v0.ev a + m • C.v1.ev a + n • C.v2.ev a) (hd : ¬ (u 0 = u 1 ∧ u 1 = u 2)) :
    Robust.RigidAt (solid a) u := by
  have lt : ∀ i, (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ (i = 6 ∧ C.two = true)) → ∀ j, j ≠ i →
      ⟪C.force a l m n u i, solid a j⟫ < ⟪C.force a l m n u i, solid a i⟫ := by
    intro i hi j hj
    rw [hu]; exact C.force_lt hT (hC i hi j hj) hl hm hn hne g0 g1 g2 g12
  have orth : ∀ i, ⟪C.force a l m n u i, u⟫ = 0 := by
    intro i
    cases h2 : C.two <;> simp [Cell.force, h2, fce3, inner_add_left, fce_orth]
  have hI : ∃ i ∈ ({1, 2, 3} : Finset (Fin 8)), ∃ j ∈ ({1, 2, 3} : Finset (Fin 8)), ∃ k ∈ ({1, 2, 3} : Finset (Fin 8)),
      ⟪solid a j - solid a i, u⟫ ≠ 0 ∧ cross (solid a j - solid a i) (solid a k - solid a i) ≠ 0 := by
    by_cases h : u 0 = u 1
    · refine ⟨2, by simp, 3, by simp, 1, by simp, ?_, fun hc => ?_⟩
      · simp only [Robust.inner3]; simp [solid]; intro hh; exact hd ⟨h, by linarith⟩
      · have := congrFun (congrArg (fun v : ℝ³ => v.ofLp) hc) 0
        norm_num [cross, solid] at this
    · refine ⟨1, by simp, 2, by simp, 3, by simp, ?_, fun hc => ?_⟩
      · simp only [Robust.inner3]; simp [solid]; intro hh; exact h (by linarith)
      · have := congrFun (congrArg (fun v : ℝ³ => v.ofLp) hc) 0
        norm_num [cross, solid] at this
  have up : ∀ I : Finset (Fin 8), {1, 2, 3} ⊆ I → ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I,
      ⟪solid a j - solid a i, u⟫ ≠ 0 ∧ cross (solid a j - solid a i) (solid a k - solid a i) ≠ 0 := by
    intro I hs
    obtain ⟨i, hi, j, hj, k, hk, h⟩ := hI
    exact ⟨i, hs hi, j, hs hj, k, hs hk, h⟩
  obtain ⟨F, hF⟩ : ∃ F, F = C.force a l m n u := ⟨_, rfl⟩
  rw [← hF] at lt orth
  cases h2 : C.two
  · obtain ⟨b1, b2⟩ := C.force_balance_one h2 a l m n u
    rw [← hF] at b1 b2
    have lt' : ∀ i ∈ ({1, 2, 3, 5} : Finset (Fin 8)), ∀ j, j ≠ i → ⟪F i, solid a j⟫ < ⟪F i, solid a i⟫ := by
      intro i hi
      refine lt i ?_
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]
    exact rigidAt_of_forces {1, 2, 3, 5} F (fun i _ => orth i) lt' b1 b2 (up _ (by decide))
  · obtain ⟨b1, b2⟩ := C.force_balance_two h2 a l m n u
    rw [← hF] at b1 b2
    have lt' : ∀ i ∈ ({1, 2, 3, 5, 6} : Finset (Fin 8)), ∀ j, j ≠ i → ⟪F i, solid a j⟫ < ⟪F i, solid a i⟫ := by
      intro i hi
      refine lt i ?_
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with h | h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h2⟩)))]
    exact rigidAt_of_forces {1, 2, 3, 5, 6} F (fun i _ => orth i) lt' b1 b2 (up _ (by decide))

/-! ### The seven triangles -/

/-- `(1, 1, 0)`, the normal of a mirror. -/
def vM : PVec := ⟨[1], [1], []⟩
/-- `(1 + a, 1 - a, 1 - a)`, where the vertices `0` and `5` have the same shadow. -/
def vE : PVec := ⟨[1, 1], [1, -1], [1, -1]⟩
/-- `(1, 1, 1)`. -/
def vO : PVec := ⟨[1], [1], [1]⟩
/-- A combination of `M`, `E`, `O` with polynomial coefficients. -/
def comb (p q r : List ℤ) : PVec :=
  ⟨padd (pmul p vM.x) (padd (pmul q vE.x) (pmul r vO.x)), padd (pmul p vM.y) (padd (pmul q vE.y) (pmul r vO.y)),
    padd (pmul p vM.z) (padd (pmul q vE.z) (pmul r vO.z))⟩
/-- A point on the side `M E`, close to the view where vertex `6` lies on the side `1 3` of the shadow. -/
def vS : PVec := comb [17, -34, 20] [-10, 30] []
/-- A point in the interior, close to the line of the views where vertex `6` lies on the side `1 3` of the shadow. -/
def vR : PVec := comb [-23, 46, 20] [-50, 110] [40, -80, 40]
/-- A point in the interior. -/
def vQ : PVec := comb [9] [4] [27]
/-- A point on the side `M O`. -/
def vm : PVec := comb [1] [] [3]

def cellMSR : Cell :=
  ⟨true, vM, vS, vR, true, false, false, false,
    ⟨[-10539, 7284, -2088], [3897, 0, 5196], [989, -2388, -5196], [-3897, 0, -5196], [3617, 4836, -5196], [-663, 0, 5196]⟩,
    ⟨[-64950, 0, 51960], [64950, 0, -51960], [38970, 0, 51960], [26430, 0, -51960], [36510, 0, -51960], [-64950, 0, 51960]⟩,
    ⟨[], [], [63000], [-61800], [], [-196800]⟩,
    ⟨[10542, 672, 4524], [-5160, 6612, -1416], [6495, 0, -5196], [2115, 0, -5196], [-5819, 0, 5196], [-1539, 4836, -5196]⟩,
    ⟨[36750, 103920, -51960], [2310, 103920, -51960], [-38610, 103920, -51960], [21330, -103920, 51960], [-90930, 103920, -51960], [90930, -103920, 51960]⟩,
    ⟨[-37800], [259800], [237000], [47100, -94200], [-117600], [250800]⟩⟩

def cellESR : Cell :=
  ⟨false, vE, vS, vR, true, false, false, false,
    ⟨[-5], [3], [5], [-1], [], [2]⟩,
    ⟨[-5], [3], [5], [-1], [], [2]⟩,
    ⟨[-5], [3], [5], [-1], [], [2]⟩,
    ⟨[], [], [], [], [], []⟩,
    ⟨[], [], [], [], [], []⟩,
    ⟨[], [], [], [], [], []⟩⟩

def cellERQ : Cell :=
  ⟨false, vE, vR, vQ, true, false, false, false,
    ⟨[-6], [6], [6], [-1], [-2], [-1]⟩,
    ⟨[-6], [6], [6], [-1], [-2], [-1]⟩,
    ⟨[-6], [6], [6], [-1], [-2], [-1]⟩,
    ⟨[], [], [], [], [], []⟩,
    ⟨[], [], [], [], [], []⟩,
    ⟨[], [], [], [], [], []⟩⟩

def cellEQO : Cell :=
  ⟨false, vE, vQ, vO, true, false, true, false,
    ⟨[-10], [18], [18], [-18], [-9], []⟩,
    ⟨[-859], [720], [720], [-360], [-720], [-720]⟩,
    ⟨[-27], [9], [27], [-9], [], [18]⟩,
    ⟨[], [], [], [], [], []⟩,
    ⟨[], [], [], [], [], []⟩,
    ⟨[], [], [], [], [], []⟩⟩

def cellQNO : Cell :=
  ⟨true, vQ, vm, vO, false, false, true, false,
    ⟨[-1], [4], [], [], [-2], [-4]⟩,
    ⟨[-1], [4], [], [], [-2], [-4]⟩,
    ⟨[-1], [4], [], [], [-2], [-4]⟩,
    ⟨[18], [3], [6], [6], [-6], []⟩,
    ⟨[18], [3], [6], [6], [-6], []⟩,
    ⟨[18], [3], [6], [6], [-6], []⟩⟩

def cellMRQ : Cell :=
  ⟨true, vM, vR, vQ, true, false, false, false,
    ⟨[-275], [400], [317], [-154], [-158], [-400]⟩,
    ⟨[-275], [400], [317], [-154], [-158], [-400]⟩,
    ⟨[-275], [400], [317], [-154], [-158], [-400]⟩,
    ⟨[-201], [-109], [-139], [-236], [-400], [-158]⟩,
    ⟨[-201], [-109], [-139], [-236], [-400], [-158]⟩,
    ⟨[-201], [-109], [-139], [-236], [-400], [-158]⟩⟩

def cellMQN : Cell :=
  ⟨true, vM, vQ, vm, true, false, false, false,
    ⟨[], [], [7], [-9], [6], [-20]⟩,
    ⟨[], [], [7], [-9], [6], [-20]⟩,
    ⟨[], [], [7], [-9], [6], [-20]⟩,
    ⟨[20], [20], [20], [7], [-20], [13]⟩,
    ⟨[20], [20], [20], [7], [-20], [13]⟩,
    ⟨[20], [20], [20], [7], [-20], [13]⟩⟩

theorem cellMSR_check : cellMSR.Check between := by decide +kernel
theorem cellESR_check : cellESR.Check between := by decide +kernel
theorem cellERQ_check : cellERQ.Check between := by decide +kernel
theorem cellEQO_check : cellEQO.Check between := by decide +kernel
theorem cellQNO_check : cellQNO.Check between := by decide +kernel
theorem cellMRQ_check : cellMRQ.Check between := by decide +kernel
theorem cellMQN_check : cellMQN.Check between := by decide +kernel

/-! ### The views `O` and `E` -/

theorem rigidAt_O {a t : ℝ} (h0 : 1 / 2 < a) (h1 : a < 1) (ht : 0 < t) : Robust.RigidAt (solid a) !₂[t, t, t] := by
  refine rigidAt_of_forces {1, 2, 3, 5, 6, 7} ![0, !₂[2, -1, -1], !₂[-1, 2, -1], !₂[-1, -1, 2], 0, !₂[-2, 1, 1], !₂[1, -2, 1], !₂[1, 1, -2]] ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Robust.inner3]; simp; ring)
  · intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> first
      | exact absurd rfl hj
      | (simp only [Robust.inner3]; simp [solid]; linarith)
  · ext k; fin_cases k <;> simp <;> ring
  · ext k; fin_cases k <;> simp [cross, solid]
  · refine ⟨1, by simp, 5, by simp, 2, by simp, ?_, fun h => ?_⟩
    · simp only [Robust.inner3]; simp [solid]; intro h; nlinarith
    · have := congrFun (congrArg (fun v : ℝ³ => v.ofLp) h) 0
      simp [cross, solid] at this
      linarith

/-- If only the vertex `i` is extreme in the direction `F`, and it does not move along `F`, then it keeps its place on the screen. -/
theorem still_of_extreme {ι : Type*} [Finite ι] {v : ι → ℝ³} {u ω τ : ℝ³}
    (hcon : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) ∧ ⟪m, cross ω (v i) + τ⟫ ≤ 0) {i : ι} {F : ℝ³} (hF : ⟪F, u⟫ = 0)
    (hs : ∀ j, j ≠ i → ⟪F, v j⟫ < ⟪F, v i⟫) : ⟪F, cross ω (v i) + τ⟫ ≤ 0 ∧ (⟪F, cross ω (v i) + τ⟫ = 0 → ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω (v i) + τ⟫ = 0) := by
  have near : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ∀ᶠ ε : ℝ in nhds 0, ⟪F + ε • n, cross ω (v i) + τ⟫ ≤ 0 := by
    intro n hn
    have ev : ∀ᶠ ε : ℝ in nhds 0, ∀ j, j ≠ i → ⟪F + ε • n, v j⟫ < ⟪F + ε • n, v i⟫ := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall fun _ h => absurd hj h
      · have c : ∀ x : ℝ³, Filter.Tendsto (fun ε : ℝ => ⟪F + ε • n, x⟫) (nhds 0) (nhds ⟪F, x⟫) := by
          intro x
          have h : Continuous fun ε : ℝ => ⟪F + ε • n, x⟫ := by fun_prop
          simpa using h.tendsto 0
        exact ((c _).eventually_lt (c _) (hs j hj)).mono fun _ h _ => h
    filter_upwards [ev] with ε hε
    obtain ⟨k, hk, hk'⟩ := hcon (F + ε • n) (by rw [inner_add_left, real_inner_smul_left, hF, hn]; ring)
    have : k = i := by
      by_contra hki
      exact absurd (hk i) (not_le.2 (hε k hki))
    exact this ▸ hk'
  refine ⟨by simpa using (near 0 (by simp)).self_of_nhds, fun eq => ?_⟩
  have half : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω (v i) + τ⟫ ≤ 0 := by
    intro n hn
    obtain ⟨ε, h, hε⟩ := (((near n hn).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioi 0)).exists
    rw [inner_add_left, eq, zero_add, real_inner_smul_left] at h
    exact nonpos_of_mul_nonpos_right h hε
  intro n hn
  have h := half (-n) (by rw [inner_neg_left, hn, neg_zero])
  rw [inner_neg_left] at h
  exact le_antisymm (half n hn) (by linarith)

/-- The view where the vertices `0` and `5` have the same shadow. -/
theorem rigidAt_E {a t : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 3 / 5) (ht : 0 < t) : Robust.RigidAt (solid a) !₂[t * (1 + a), t * (1 - a), t * (1 - a)] := by
  intro ω τ hω
  by_contra hcon
  push Not at hcon
  -- the forces at the vertices 2 and 3
  have T : ∀ α : ℝ, -4 ≤ α → α ≤ 4 → ∀ j : Fin 8,
      (j ≠ 2 → ⟪!₂[-2 * (1 - a) * α, (1 + a) * α + 40, (1 + a) * α - 40], solid a j⟫ <
        ⟪!₂[-2 * (1 - a) * α, (1 + a) * α + 40, (1 + a) * α - 40], solid a 2⟫) ∧
      (j ≠ 3 → ⟪!₂[-2 * (1 - a) * α, (1 + a) * α - 40, (1 + a) * α + 40], solid a j⟫ <
        ⟪!₂[-2 * (1 - a) * α, (1 + a) * α - 40, (1 + a) * α + 40], solid a 3⟫) := by
    intro α l1 l2 j
    have H : ∀ P : ℝ, -6 ≤ P → P ≤ 6 → -24 ≤ α * P ∧ α * P ≤ 24 := by
      intro P p1 p2
      constructor <;> linarith only [mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 p1), mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 p2),
        mul_nonneg (sub_nonneg.2 l2) (sub_nonneg.2 p1), mul_nonneg (sub_nonneg.2 l2) (sub_nonneg.2 p2)]
    have i1 := H (2 * (1 - a) - 4 * a) (by linarith) (by linarith)
    have i2 := H (2 * (1 - a) + 4) (by linarith) (by linarith)
    have i3 := H (2 * (1 - a) + 4 * a ^ 2) (by nlinarith only [h0, h1]) (by nlinarith only [h0, h1])
    have i4 := H (2 * (1 - a) - 2 * a * (1 - a)) (by nlinarith only [h0, h1]) (by nlinarith only [h0, h1])
    refine ⟨fun hj => ?_, fun hj => ?_⟩ <;> fin_cases j <;> first
      | exact absurd rfl hj
      | (simp only [Robust.inner3]; simp [solid]; linarith [i1.1, i2.1, i3.1, i4.1])
  have o : ∀ α k : ℝ, ⟪!₂[-2 * (1 - a) * α, (1 + a) * α + k, (1 + a) * α - k], !₂[t * (1 + a), t * (1 - a), t * (1 - a)]⟫ = 0 := by
    intro α k; simp only [Robust.inner3]; simp; ring
  have s1 := still_of_extreme hcon (i := 1) (F := !₂[2 * (1 - a), -(1 + a), -(1 + a)]) (by simp only [Robust.inner3]; simp; ring) (by
    intro j hj
    fin_cases j <;> first
      | exact absurd rfl hj
      | (simp only [Robust.inner3]; simp [solid]; nlinarith))
  -- a system of forces in balance, with a force at vertex 0 or 5 that does no positive work
  have key : ∀ α X : ℝ, -4 ≤ α → α ≤ 4 → 0 < 1 + 2 * α → X ≤ 0 →
      (1 + 2 * α) * ⟪!₂[2 * (1 - a), -(1 + a), -(1 + a)], cross ω (solid a 1) + τ⟫ +
        ⟪!₂[-2 * (1 - a) * α, (1 + a) * α + 40, (1 + a) * α - 40], cross ω (solid a 2) + τ⟫ +
        ⟪!₂[-2 * (1 - a) * α, (1 + a) * α - 40, (1 + a) * α + 40], cross ω (solid a 3) + τ⟫ + X = 0 → False := by
    intro α X l1 l2 l3 hX hsum
    have s2 := still_of_extreme hcon (o α 40) fun j hj => (T α l1 l2 j).1 hj
    have s3 := still_of_extreme hcon (i := 3) (F := !₂[-2 * (1 - a) * α, (1 + a) * α - 40, (1 + a) * α + 40])
      (by simpa [sub_eq_add_neg] using o α (-40)) fun j hj => (T α l1 l2 j).2 hj
    have c1 := mul_nonneg l3.le (neg_nonneg.2 s1.1)
    have e1 : (1 + 2 * α) * ⟪!₂[2 * (1 - a), -(1 + a), -(1 + a)], cross ω (solid a 1) + τ⟫ = 0 := by
      linarith only [hX, hsum, c1, s2.1, s3.1]
    have e2 : ⟪!₂[-2 * (1 - a) * α, (1 + a) * α + 40, (1 + a) * α - 40], cross ω (solid a 2) + τ⟫ = 0 := by
      linarith only [hX, hsum, c1, s2.1, s3.1]
    have e3 : ⟪!₂[-2 * (1 - a) * α, (1 + a) * α - 40, (1 + a) * α + 40], cross ω (solid a 3) + τ⟫ = 0 := by linarith [s2.1, s3.1]
    refine hω (eq_zero_of_still (s1.2 ((mul_eq_zero.1 e1).resolve_left l3.ne')) (s2.2 e2) (s3.2 e3) ?_ fun h => ?_)
    · simp only [Robust.inner3]; simp [solid]; intro h; nlinarith only [h0, ht, h]
    · have := congrFun (congrArg (fun v : ℝ³ => v.ofLp) h) 0
      norm_num [cross, solid] at this
  obtain ⟨i, hi, hi'⟩ := hcon !₂[-2 * (1 - a), 1 + a, 1 + a] (by simp only [Robust.inner3]; simp; ring)
  have i05 : i = 0 ∨ i = 5 := by
    have := hi 0
    fin_cases i <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (exfalso; simp only [Robust.inner3] at this; simp [solid] at this; nlinarith)
  rcases i05 with rfl | rfl
  · obtain ⟨α, hα⟩ : ∃ α, 2 * a * α = 1 - a := ⟨(1 - a) / (2 * a), by field_simp⟩
    have l1 : 0 < α := by by_contra hc; nlinarith
    have l2 : α < 4 := by nlinarith
    refine key α _ (by linarith) l2.le (by linarith) hi' ?_
    simp only [Robust.inner3]; simp [solid, cross]
    linear_combination 4 * (ω 1 - ω 2) * hα
  · obtain ⟨α, hα⟩ : ∃ α, 8 * a * α = (1 + a) * (1 - 3 * a) := ⟨(1 + a) * (1 - 3 * a) / (8 * a), by field_simp⟩
    have l1 : α < 0 := by by_contra hc; nlinarith only [h0, h1, hα, hc]
    have l2 : 0 < 1 + 2 * α := by
      have : 0 < 4 * a * (1 + 2 * α) := by nlinarith
      exact pos_of_mul_pos_right this (by linarith)
    refine key α _ (by linarith) (by linarith) l2 hi' ?_
    simp only [Robust.inner3]; simp [solid, cross]
    linear_combination (ω 1 - ω 2) * hα

/-! ### All views -/

/-- Subtract a positive vector until a coordinate vanishes. -/
theorem fan {x y z p q r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∃ t, 0 ≤ t ∧ 0 ≤ x - t * p ∧ 0 ≤ y - t * q ∧ 0 ≤ z - t * r ∧ (x - t * p = 0 ∨ y - t * q = 0 ∨ z - t * r = 0) := by
  have key : ∀ t, t = x / p ∨ t = y / q ∨ t = z / r → t ≤ x / p → t ≤ y / q → t ≤ z / r →
      ∃ t, 0 ≤ t ∧ 0 ≤ x - t * p ∧ 0 ≤ y - t * q ∧ 0 ≤ z - t * r ∧ (x - t * p = 0 ∨ y - t * q = 0 ∨ z - t * r = 0) := by
    intro t h a b c
    refine ⟨t, ?_, by have := (le_div_iff₀ hp).1 a; linarith, by have := (le_div_iff₀ hq).1 b; linarith, by have := (le_div_iff₀ hr).1 c; linarith, ?_⟩
    · rcases h with rfl | rfl | rfl <;> positivity
    · rcases h with rfl | rfl | rfl
      · left; field_simp; ring
      · right; left; field_simp; ring
      · right; right; field_simp; ring
  rcases le_total (x / p) (y / q) with h | h <;> rcases le_total (x / p) (z / r) with h' | h' <;> rcases le_total (y / q) (z / r) with h'' | h''
  · exact key _ (Or.inl rfl) le_rfl h h'
  · exact key _ (Or.inl rfl) le_rfl h h'
  · exact key _ (Or.inr (Or.inr rfl)) h' (h'.trans h) le_rfl
  · exact key _ (Or.inr (Or.inr rfl)) h' h'' le_rfl
  · exact key _ (Or.inr (Or.inl rfl)) h le_rfl h''
  · exact key _ (Or.inr (Or.inr rfl)) (h''.trans h) h'' le_rfl
  · exact key _ (Or.inr (Or.inl rfl)) h le_rfl h''
  · exact key _ (Or.inr (Or.inr rfl)) h' h'' le_rfl

/-- The view with the coordinates `x`, `y`, `z` with respect to `M`, `E`, `O`. -/
noncomputable def at3 (a x y z : ℝ) : ℝ³ := !₂[x + (1 + a) * y + z, x + (1 - a) * y + z, (1 - a) * y + z]

/-- The coordinates of the corners of a cell determine the views in it. -/
theorem Cell.rigidAt3 (C : Cell) {T : SignTest} (hC : C.Check T) {a : ℝ} (hT : T.Sound a) (ha : 0 < a) {l m n x y z : ℝ} (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (g0 : C.s0 = true → ¬ (m = 0 ∧ n = 0)) (g1 : C.s1 = true → ¬ (l = 0 ∧ n = 0))
    (g2 : C.s2 = true → ¬ (l = 0 ∧ m = 0)) (g12 : C.s12 = true → l ≠ 0) (hu : at3 a x y z = l • C.v0.ev a + m • C.v1.ev a + n • C.v2.ev a) (hd : ¬ (x = 0 ∧ y = 0)) :
    Robust.RigidAt (solid a) (at3 a x y z) := by
  have hd' : ¬ ((at3 a x y z) 0 = (at3 a x y z) 1 ∧ (at3 a x y z) 1 = (at3 a x y z) 2) := by
    rintro ⟨e1, e2⟩
    have e1' : x + (1 + a) * y + z = x + (1 - a) * y + z := e1
    have e2' : x + (1 - a) * y + z = (1 - a) * y + z := e2
    have hx : x = 0 := by linarith
    have hy : a * y = 0 := by linarith
    exact hd ⟨hx, (mul_eq_zero.1 hy).resolve_left ha.ne'⟩
  refine C.rigidAt hC hT hl hm hn ?_ g0 g1 g2 g12 hu hd'
  rintro ⟨rfl, rfl, rfl⟩
  apply hd'; rw [hu]; simp

theorem rigidAt_at3 {a x y z : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hM : ¬ (y = 0 ∧ z = 0)) : Robust.RigidAt (solid a) (at3 a x y z) := by
  have a1 : a < 1 := by nlinarith
  have ha : 0 < a := by linarith
  have hT := between_sound h0 h1
  have pb : 0 < (1 - a) ^ 2 := pow_pos (by linarith) 2
  by_cases hE : x = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hE
    have : at3 a 0 y 0 = !₂[y * (1 + a), y * (1 - a), y * (1 - a)] := by ext k; fin_cases k <;> simp [at3] <;> ring
    rw [this]; exact rigidAt_E h0.le (by nlinarith only [h1, pb]) (hy.lt_of_ne' fun h => hM ⟨h, rfl⟩)
  by_cases hO : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hO
    have : at3 a 0 0 z = !₂[z, z, z] := by ext k; fin_cases k <;> simp [at3]
    rw [this]; exact rigidAt_O h0 a1 (hz.lt_of_ne' fun h => hM ⟨rfl, h⟩)
  -- the coordinates of the seven corners
  obtain ⟨t, t0, x0, y0, z0, h⟩ := fan hx hy hz (show (0 : ℝ) < 9 by norm_num) (show (0 : ℝ) < 4 by norm_num) (show (0 : ℝ) < 27 by norm_num)
  obtain ⟨x', ex⟩ : ∃ x', x' = x - t * 9 := ⟨_, rfl⟩
  obtain ⟨y', ey⟩ : ∃ y', y' = y - t * 4 := ⟨_, rfl⟩
  obtain ⟨z', ez⟩ : ∃ z', z' = z - t * 27 := ⟨_, rfl⟩
  rw [← ex] at x0 h; rw [← ey] at y0 h; rw [← ez] at z0 h
  obtain rfl : x = x' + t * 9 := by linarith only [ex]
  obtain rfl : y = y' + t * 4 := by linarith
  obtain rfl : z = z' + t * 27 := by linarith
  rcases h with h | h | h
  · -- E, Q, O
    subst h
    refine cellEQO.rigidAt3 cellEQO_check hT ha y0 t0 z0 ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
    · rintro - ⟨rfl, rfl⟩; exact hE (by simp)
    · simp [cellEQO]
    · rintro - ⟨rfl, rfl⟩; exact hO (by simp)
    · ext k; fin_cases k <;> simp [at3, cellEQO, comb, vE, vQ, vO, vM, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
  · subst h
    rcases le_total z' (3 * x') with g | g
    · -- M, Q, m
      refine cellMQN.rigidAt3 cellMQN_check hT ha (l := x' - z' / 3) (m := t) (n := z' / 3) (by linarith) t0 (by linarith) ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
      · rintro - ⟨rfl, g'⟩; exact hM ⟨by simp, by linarith⟩
      · simp [cellMQN]
      · simp [cellMQN]
      · ext k; fin_cases k <;> simp [at3, cellMQN, comb, vE, vQ, vO, vM, vm, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
    · -- Q, m, O
      refine cellQNO.rigidAt3 cellQNO_check hT ha (l := t) (m := x') (n := z' - 3 * x') t0 x0 (by linarith) ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
      · simp [cellQNO]
      · simp [cellQNO]
      · rintro - ⟨rfl, rfl⟩; exact hO (by simp)
      · ext k; fin_cases k <;> simp [at3, cellQNO, comb, vE, vQ, vO, vM, vm, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
  · subst h
    -- the coordinates of `R` with respect to `M`, `E`, `Q`
    have r3 : 0 < 40 * (1 - a) ^ 2 / 27 := by positivity
    have r1 : 0 < 20 * (1 - a) ^ 2 + 43 * (2 * a - 1) - 9 * (40 * (1 - a) ^ 2 / 27) := by linarith only [h0, pb]
    have r2 : 0 < 10 * (3 * a - 1) + 40 * (2 * a - 1) - 4 * (40 * (1 - a) ^ 2 / 27) := by linarith only [h0, h1, pb]
    obtain ⟨s, s0, x1, y1, t1, h⟩ := fan x0 y0 t0 r1 r2 r3
    rcases h with h | h | h
    · -- E, R, Q
      refine cellERQ.rigidAt3 cellERQ_check hT ha (m := s) y1 s0 t1 ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
      · rintro - ⟨g1, g2⟩
        rw [g1] at h g2
        exact hE ⟨by linarith only [t0, x0, h, g2], by linarith only [t0, g2]⟩
      · simp [cellERQ]
      · simp [cellERQ]
      · obtain rfl : x' = s * (20 * (1 - a) ^ 2 + 43 * (2 * a - 1) - 9 * (40 * (1 - a) ^ 2 / 27)) := by linarith only [x1, h]
        ext k; fin_cases k <;> simp [at3, cellERQ, comb, vE, vQ, vO, vM, vR, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
    · -- M, R, Q
      refine cellMRQ.rigidAt3 cellMRQ_check hT ha (m := s) x1 s0 t1 ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
      · rintro - ⟨g1, g2⟩
        rw [g1] at h g2
        exact hM ⟨by linarith only [t0, y0, h, g2], by linarith only [t0, g2]⟩
      · simp [cellMRQ]
      · simp [cellMRQ]
      · obtain rfl : y' = s * (10 * (3 * a - 1) + 40 * (2 * a - 1) - 4 * (40 * (1 - a) ^ 2 / 27)) := by linarith only [y1, h]
        ext k; fin_cases k <;> simp [at3, cellMRQ, comb, vE, vQ, vO, vM, vR, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
    · obtain ⟨X, eX⟩ : ∃ X, X = x' - s * (20 * (1 - a) ^ 2 + 43 * (2 * a - 1) - 9 * (40 * (1 - a) ^ 2 / 27)) := ⟨_, rfl⟩
      obtain ⟨Y, eY⟩ : ∃ Y, Y = y' - s * (10 * (3 * a - 1) + 40 * (2 * a - 1) - 4 * (40 * (1 - a) ^ 2 / 27)) := ⟨_, rfl⟩
      rw [← eX] at x1; rw [← eY] at y1
      obtain rfl : x' = X + s * (20 * (1 - a) ^ 2 + 43 * (2 * a - 1) - 9 * (40 * (1 - a) ^ 2 / 27)) := by linarith only [eX]
      obtain rfl : y' = Y + s * (10 * (3 * a - 1) + 40 * (2 * a - 1) - 4 * (40 * (1 - a) ^ 2 / 27)) := by linarith only [eY]
      obtain rfl : t = s * (40 * (1 - a) ^ 2 / 27) := by linarith only [t1, h]
      -- the coordinates of `S` with respect to `M` and `E`
      obtain ⟨m, hm⟩ : ∃ m, m = 20 * (1 - a) ^ 2 + 3 * (2 * a - 1) := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = 10 * (3 * a - 1) := ⟨_, rfl⟩
      have m0 : 0 < m := by rw [hm]; linarith only [h0, pb]
      have e0 : 0 < e := by rw [he]; linarith only [h0, h1, pb]
      rcases le_total (X * e) (Y * m) with g | g
      · -- E, S, R
        refine cellESR.rigidAt3 cellESR_check hT ha (l := Y - X / m * e) (m := X / m) (n := s) ?_ (by positivity) s0 ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
        · have : X / m * e = X * e / m := by ring
          rw [this, sub_nonneg, div_le_iff₀ m0]; exact g
        · rintro - ⟨g1, rfl⟩
          have : X = 0 := (div_eq_zero_iff.1 g1).resolve_right m0.ne'
          exact hE (by simp [this])
        · simp [cellESR]
        · simp [cellESR]
        · obtain ⟨c, hc⟩ : ∃ c, c = X / m := ⟨_, rfl⟩
          obtain rfl : X = c * m := by rw [hc]; field_simp
          rw [← hc, hm, he]
          ext k; fin_cases k <;> simp [at3, cellESR, comb, vE, vO, vM, vR, vS, PVec.ev, ev, ev_padd, ev_pmul] <;> ring
      · -- M, S, R
        refine cellMSR.rigidAt3 cellMSR_check hT ha (l := X - Y / e * m) (m := Y / e) (n := s) ?_ (by positivity) s0 ?_ ?_ ?_ (fun h => absurd h Bool.false_ne_true) ?_ hO
        · have : Y / e * m = Y * m / e := by ring
          rw [this, sub_nonneg, div_le_iff₀ e0]; exact g
        · rintro - ⟨g1, rfl⟩
          have : Y = 0 := (div_eq_zero_iff.1 g1).resolve_right e0.ne'
          exact hM (by simp [this])
        · simp [cellMSR]
        · simp [cellMSR]
        · obtain ⟨c, hc⟩ : ∃ c, c = Y / e := ⟨_, rfl⟩
          obtain rfl : Y = c * e := by rw [hc]; field_simp
          rw [← hc, hm, he]
          ext k; fin_cases k <;> simp [at3, cellMSR, comb, vE, vO, vM, vR, vS, PVec.ev, ev, ev_padd, ev_pmul] <;> ring

/-- **For `1/2 < a ≤ 1/√3` the solid is not locally Rupert.** -/
theorem not_isLocallyRupert_of_mem {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 ≤ 1) : ¬ IsLocallyRupert (univ.image (solid a)) := by
  refine Wall.not_isLocallyRupert_of_views h0.le h1 fun x y z hz hy hx _ h hM => ?_
  have ha : 0 < a := by linarith
  have e : !₂[x, y, z] = at3 a (y - z) ((x - y) / (2 * a)) (z - (1 - a) * ((x - y) / (2 * a))) := by
    have hw : (x - y) / (2 * a) * (2 * a) = x - y := div_mul_cancel₀ _ (by positivity)
    generalize (x - y) / (2 * a) = w at hw ⊢
    ext k; fin_cases k
    all_goals simp [at3]
    linarith
  rw [e]
  refine rigidAt_at3 h0 h1 (by linarith) (div_nonneg (by linarith) (by linarith)) ?_ ?_
  · rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  · rintro ⟨g1, g2⟩
    rw [g1, mul_zero, sub_zero] at g2
    exact hM ⟨by linarith [(div_eq_zero_iff.1 g1).resolve_right (by linarith)], g2⟩

/-- For `1/2 < a < 1/√3` the views `(x, y, z)` with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z` are rigid to first order, except the normal `(1, 1, 0)`. -/
theorem rigidAt_views {a : ℝ} (h0 : 1 / 2 < a) (h1 : 3 * a ^ 2 < 1) (x y z : ℝ) (_hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (h : (1 - a) * (x - y) ≤ 2 * a * z) (hM : ¬ (x = y ∧ z = 0)) : Robust.RigidAt (solid a) !₂[x, y, z] := by
  have ha : 0 < a := by linarith
  have e : !₂[x, y, z] = at3 a (y - z) ((x - y) / (2 * a)) (z - (1 - a) * ((x - y) / (2 * a))) := by
    have hw : (x - y) / (2 * a) * (2 * a) = x - y := div_mul_cancel₀ _ (by positivity)
    generalize (x - y) / (2 * a) = w at hw ⊢
    ext k; fin_cases k
    all_goals simp [at3]
    linarith
  rw [e]
  refine rigidAt_at3 h0 h1.le (by linarith) (div_nonneg (by linarith) (by linarith)) ?_ ?_
  · rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  · rintro ⟨g1, g2⟩
    rw [g1, mul_zero, sub_zero] at g2
    exact hM ⟨by linarith only [hx, (div_eq_zero_iff.1 g1).resolve_right (by linarith only [h0])], g2⟩

end TriakisTetrahedron
