module

public import Duopyramid.DuopyramidPacked

/-! Contract the ordinary and transverse Gram matrices before computing
the degree-six test. The real interpretation and its proof are erased
from the kernel's evaluation path by projecting to Term.word. -/

@[expose] public section
namespace TriangularDuopyramid.Packed

noncomputable section

structure Term (w d : ℕ) where
  word : Word
  eval : Point → ℝ
  valid : ∀ x, Represents w x d word (eval x)

variable {w d e : ℕ}

def Term.add (a b : Term w d) : Term w d :=
  ⟨a.word.plus b.word,fun x => a.eval x + b.eval x,
    fun x => (a.valid x).plus (b.valid x)⟩

def Term.mul (a : Term w d) (b : Term w e) : Term w (d+e) :=
  ⟨a.word.times b.word,fun x => a.eval x * b.eval x,
    fun x => (a.valid x).times (b.valid x)⟩

def Term.scale (n : ℤ) (a : Term w d) : Term w d :=
  ⟨a.word.scale n,fun x => (n : ℝ)*a.eval x,fun x => (a.valid x).scale n⟩

def Term.sub (a b : Term w d) := a.add (b.scale (-1))
def Term.sq (a : Term w d) := a.mul a

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Linear := Four ℤ
abbrev Axis := Four Linear

def variableTerm (w : ℕ) (m : Expo) (h : m.degree = 1) : Term w 1 where
  word := ⟨(2^(w+1) : ℤ)^m.key,1⟩
  eval := m.val
  valid := by
    intro x
    refine ⟨Unit,inferInstance,fun _ => m,fun _ => 1,?_⟩
    simp [h]

def linear (w : ℕ) (v : Linear) : Term w 1 :=
  let x := variableTerm w ⟨1,0,0,0⟩ rfl
  let y := variableTerm w ⟨0,1,0,0⟩ rfl
  let z := variableTerm w ⟨0,0,1,0⟩ rfl
  let t := variableTerm w ⟨0,0,0,1⟩ rfl
  ((x.scale v.a).add (y.scale v.b)).add ((z.scale v.c).add (t.scale v.d))

theorem linear_eval (v : Linear) (x : Point) :
    (linear w v).eval x = v.a*x.x + v.b*x.y + (v.c*x.z + v.d*x.t) := by
  simp [linear,Term.add,Term.scale,variableTerm,Expo.val]

def Four.map {α β : Type} (f : α → β) (v : Four α) : Four β :=
  ⟨f v.a,f v.b,f v.c,f v.d⟩

abbrev Vec (w : ℕ) := Four (Term w 1)

def dot (x y : Vec w) : Term w 2 :=
  ((x.a.mul y.a).add ((x.b.mul y.b).scale 3)).add
    ((x.c.mul y.c).add ((x.d.mul y.d).scale 3))

def area (x y : Vec w) : Term w 2 := (x.a.mul y.b).sub (x.b.mul y.a)

def weight (f : Four (Term w d)) : Term w d :=
  ((f.a.add f.c).scale 3).add (f.b.add f.d)

def combine (z : Four ℤ) (f : Four (Vec w)) : Vec w :=
  let col (j : Vec w → Term w 1) :=
    weight ⟨(j f.a).scale z.a,(j f.b).scale z.b,
            (j f.c).scale z.c,(j f.d).scale z.d⟩
  ⟨col Four.a,col Four.b,col Four.c,col Four.d⟩

structure Input where
  t : Linear
  axis : Axis
  contrasts : Four Axis

structure Witness where
  p : ℤ
  q : ℤ
  r : ℤ
  z : Four ℤ

def Witness.norm (v : Witness) :=
  3*v.z.a^2 + v.z.b^2 + 3*v.z.c^2 + v.z.d^2

def Witness.ok (v : Witness) : Bool :=
  decide (0 < v.p) && decide (0 < v.r) && decide (v.r ≤ v.q) && decide (0 < v.norm)

/-- N times each of the normalized quantities. The last entry is
N times the ordinary energy in the *unnormalized* witness direction. -/
structure Totals (w : ℕ) where
  n : Term w 6
  ordinary : Term w 6
  transverse : Term w 6
  along : Term w 6

def totals (w : ℕ) (input : Input) (z : Four ℤ) : Totals w :=
  let t := linear w input.t
  let d := input.axis.map (linear w)
  let f := input.contrasts.map (Four.map (linear w))
  let h := d.a.sq.add (d.b.sq.scale 3)
  let k := dot d d
  let kh := k.mul h
  let n := (kh.mul t.sq).scale 36
  let a := weight (f.map fun v => dot v v)
  let b := weight (f.map fun v => (dot d v).sq)
  let c := weight (f.map fun v => (area d v).sq)
  let y := (k.mul c).scale 3
  let ordinary := ((kh.mul a).sub (h.mul b)).sub y
  let u := combine z f
  let along := ((kh.mul (dot u u)).sub (h.mul (dot d u).sq)).sub
    ((k.mul (area d u).sq).scale 3)
  ⟨n,ordinary,y,along⟩

def slack (v : Witness) (s : Totals w) : Term w 6 :=
  let p := v.p
  let q := v.q
  let r := v.r
  let l := v.norm
  let cost := (s.transverse.scale (4*q*r*l)).add (s.ordinary.scale (p*q*l))
  let cost := if q = r then cost else cost.sub (s.along.scale (p*(q-r)))
  (s.n.scale (16*p*q*r*l)).sub (cost.scale (p+q+r))

def verify (w : ℕ) (input : Input) (v : Witness) : Bool :=
  v.ok && check w (slack v (totals w input v.z)).word

theorem verify_sound (input : Input) (v : Witness) (ok : verify w input v = true)
    (x : Point) (hx : x.Nonneg) :
    let s := totals w input v.z
    let p : ℝ := v.p
    let q : ℝ := v.q
    let r : ℝ := v.r
    let l : ℝ := v.norm
    0 < p ∧ 0 < r ∧ r ≤ q ∧ 0 < l ∧
    (p+q+r)*(4*q*r*l*s.transverse.eval x + p*q*l*s.ordinary.eval x -
      p*(q-r)*s.along.eval x) ≤ 16*p*q*r*l*s.n.eval x := by
  simp only [verify,Bool.and_eq_true,Witness.ok,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,hr⟩,hq⟩,hl⟩,hc⟩ := ok
  have h := sound (Term.valid _ x) hx hc
  refine ⟨by exact_mod_cast hp, by exact_mod_cast hr, by exact_mod_cast hq,
    by exact_mod_cast hl, ?_⟩
  by_cases e : v.q = v.r <;>
    simp [slack,e,Term.sub,Term.add,Term.scale] at h ⊢ <;> linarith only [h]

open Nuclear EdgeOn

/-- Interface to the geometric part of the proof. Supply the three
energy identities in the screen basis, with unnormalized scores and
witness direction. The common positive scale is N/6. -/
theorem verify_dual (input : Input) (v : Witness) (ok : verify w input v = true)
    (t : Point) (ht : t.Nonneg) {U : Columns} (hu : Probe U)
    (x y z h : Scores) (hn : energy h = (v.norm : ℝ))
    (c : ℝ) (hc : 0 < c)
    (den : (totals w input v.z).n.eval t = 6*c)
    (ey : (totals w input v.z).transverse.eval t = c*energy y)
    (exz : (totals w input v.z).ordinary.eval t = c*(energy x + energy z))
    (proj : (totals w input v.z).along.eval t =
      c*(EdgeOn.dot x h ^ 2 + EdgeOn.dot z h ^ 2)) :
    EdgeOn.dot (U 0) x + 2*EdgeOn.dot (U 1) y + EdgeOn.dot (U 2) z ≤ 24 := by
  obtain ⟨hp,hr,order,hl,le⟩ := verify_sound input v ok t ht
  rw [den,ey,exz,proj,← hn] at le
  apply Rank.cleared hu x y z h (hn.symm ▸ hl) hp (lt_of_lt_of_le hr order) hr order
  apply le_of_mul_le_mul_left _ hc
  linarith only [le]

end
end TriangularDuopyramid.Packed
