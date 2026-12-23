module
public import Duopyramid.DuopyramidFrame
@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear EdgeOn
noncomputable section

def raw (s : ℕ) (p : Point) (i : Fin 6) : V :=
  (coords (row s i.val)).map (value p)

def screen (Y : Columns) (s : ℕ) (p : Point) : Columns :=
  fun k i => ev (Y k) (raw s p i)

def con (x : Scores) : Four ℝ :=
  ⟨x 0-x 1,x 0+x 1-2*x 2,x 3-x 4,x 3+x 4-2*x 5⟩

theorem discrepancy (Y : Columns) (s : ℕ) (p : Point) (k : Fin 3) :
    ev (Y k) (atPoint (box s) p).axis = difference (screen Y s p k) := by
  simp [difference,screen,raw,coords,box,atPoint,Four.map,value,plus,minus,triple,ev,inner4]
  ring

theorem contrast (Y : Columns) (s : ℕ) (p : Point) (k : Fin 3) :
    (atPoint (box s) p).contrasts.map (ev (Y k)) = con (screen Y s p k) := by
  simp [con,screen,raw,coords,box,atPoint,Four.map,value,plus,minus,Packed.first,
    Packed.second,ev,inner4]
  repeat' first | constructor | ring

theorem axis_pos {s : ℕ} (ne : Enum.det s ≠ 0) (p : Point) (hp : p.x = 1) :
    0 < size (atPoint (box s) p).axis := by
  let d := (box s).axis
  change 0 < size (d.map (value p))
  by_contra! bad
  simp only [size,inner4,Four.map,← sq] at bad
  have e (v : Linear) (h : value p v = 0) :
      (v.a : ℝ) = -v.b*p.y - v.c*p.z - v.d*p.t := by
    simp only [value,hp] at h
    linarith
  have A := e d.a (by nlinarith [sq_nonneg (value p d.b),sq_nonneg (value p d.c),
                                sq_nonneg (value p d.d)])
  have B := e d.b (by nlinarith [sq_nonneg (value p d.a),sq_nonneg (value p d.c),
                                sq_nonneg (value p d.d)])
  have C := e d.c (by nlinarith [sq_nonneg (value p d.a),sq_nonneg (value p d.b),
                                sq_nonneg (value p d.d)])
  have D := e d.d (by nlinarith [sq_nonneg (value p d.a),sq_nonneg (value p d.b),
                                sq_nonneg (value p d.c)])
  apply ne
  apply Int.cast_injective (α := ℝ)
  unfold d at A B C D
  simp only [Enum.det]
  simp only [Enum.minor,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_zero,A,B,C,D]
  ring

def squares (v : Four ℝ) := weighted (v.map fun a => a^2)

theorem cenergy (x : Scores) (h : difference x = 0) :
    squares (con x) = 6*energy (center x) := by
  have a := variance x
  simp [difference] at h
  simp [squares,weighted,con,Four.map,energy,Fin.sum_univ_six] at a ⊢
  rw [show x 5 = x 0+x 1+x 2-x 3-x 4 by linarith] at a ⊢
  linarith only [a]

def testDir (z : Four ℤ) : Scores :=
  let a : ℝ := z.a
  let b : ℝ := z.b
  let c : ℝ := z.c
  let d : ℝ := z.d
  (√6)⁻¹ • ![3*a+b,-3*a+b,-2*b,3*c+d,-3*c+d,-2*d]

theorem dir_norm (v : Packed.Witness) : energy (testDir v.z) = (v.norm : ℝ) := by
  simp [energy,testDir,Packed.Witness.norm,Fin.sum_univ_six,mul_pow,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  ring

theorem dir_val {f : Four V} {a x : Scores} (h : f.map (ev a) = con x) (z : Four ℤ) :
    ev a (direction z f) ^ 2 = 6*EdgeOn.dot (center x) (testDir z)^2 := by
  let g (u : Four ℝ) := 3*z.a*u.a + z.b*u.b + 3*z.c*u.c + z.d*u.d
  have e : ev a (direction z f) = g (f.map (ev a)) := by
    simp [direction,ev,Four.map,weighted,g,inner4]; ring
  rw [e,h]
  have t : EdgeOn.dot (center x) (testDir z) = (√6)⁻¹ * g (con x) := by
    simp [EdgeOn.dot,Fin.sum_univ_six,testDir,center,shift,con,g]
    ring
  rw [t,mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  ring

theorem geometry {Y : Columns} (h : Frame Y) (s : State) (t : s.t = 1)
    (hd : 0 < size s.axis) (null : ∀ k, ev (Y k) s.axis = 0)
    (C : Columns) (bal : ∀ k, difference (C k) = 0)
    (hc : ∀ k, s.contrasts.map (ev (Y k)) = con (C k)) (v : Packed.Witness) :
    let c := 6 * (size s.axis * hsq s.axis)
    let z := v.z
    let f := energies s z
    0 < c ∧ f.n = 6*c ∧ f.transverse = c*energy (center (C 1)) ∧
    f.ordinary = c*(energy (center (C 0)) + energy (center (C 2))) ∧
    f.along = c*(EdgeOn.dot (center (C 0)) (testDir z)^2 +
      EdgeOn.dot (center (C 2)) (testDir z)^2) := by
  let d := s.axis
  let f := s.contrasts
  let k := size d
  let m := hsq d
  have mp : 0 < m := by
    change 0 < hsq s.axis
    linarith only [strict_axis h _ hd null,size_sum s.axis,hd]
  have kp : 0 < k := hd
  have tr (u : V) : m * ev (Y 1) u ^ 2 = 3 * cross d u ^ 2 := y_formula h d (null 1) u
  have both (u : V) : k*m*inner4 u u - m*(inner4 d u)^2 - 3*(k*cross d u^2) =
      k*m*(ev (Y 0) u^2 + ev (Y 2) u^2) := by
    have e := parseval h.probe d hd null u
    change k * (_ + _ + _) = k * inner4 u u - _ at e
    linarith only [congrArg (m * ·) e,congrArg (k * ·) (tr u)]
  have en (i) : squares (f.map (ev (Y i))) = 6*energy (center (C i)) :=
    (congrArg squares (hc i)).trans (cenergy _ (bal i))
  simp only [energies,t]
  change 0 < 6*(k*m) ∧ 36*(k*m*1^2) = 6*(6*(k*m)) ∧
    3*(k*weighted (f.map fun u => cross d u ^ 2)) = _ ∧
    k*m*weighted (f.map fun u => inner4 u u) - m*weighted (f.map fun u => inner4 d u ^ 2) -
      3*(k*weighted (f.map fun u => cross d u ^ 2)) = _ ∧
    k*m*inner4 (direction v.z f) (direction v.z f) -
      m*(inner4 d (direction v.z f))^2 - 3*(k*cross d (direction v.z f)^2) = _
  refine ⟨by positivity,by ring,?_,?_,?_⟩
  · change _ = 6*(k*m)*_
    have e := en 1
    simp only [weighted,Four.map,squares] at e ⊢
    linarith only [congrArg (k*m * ·) e,congrArg (k * ·) (tr f.a),
      congrArg (k * ·) (tr f.b),congrArg (k * ·) (tr f.c),congrArg (k * ·) (tr f.d)]
  · change _ = 6*(k*m)*_
    have e := en 0
    have g := en 2
    simp only [weighted,Four.map,squares] at e g ⊢
    linarith only [congrArg (k*m * ·) e,congrArg (k*m * ·) g,
      both f.a,both f.b,both f.c,both f.d]
  · change _ = 6*(k*m)*_
    rw [both]
    unfold f
    rw [dir_val (hc 0),dir_val (hc 2)]
    ring

end
end TriangularDuopyramid.Wiring
