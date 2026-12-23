module

public import Duopyramid.DuopyramidChunk

/-! Numerical certificate on an entire cone, including both children
of every split. The tree contains no leaf coordinates. -/
@[expose] public section
namespace TriangularDuopyramid.Packed

noncomputable section

def change (f : Linear → Linear) (s : Input) : Input :=
  ⟨f s.t, s.axis.map f, s.contrasts.map (Four.map f)⟩

def value (p : Point) (a : Linear) :=
  a.a*p.x + a.b*p.y + (a.c*p.z + a.d*p.t)

structure State where
  t : ℝ
  axis : Four ℝ
  contrasts : Four (Four ℝ)

def atPoint (s : Input) (p : Point) : State :=
  ⟨value p s.t, s.axis.map (value p), s.contrasts.map (Four.map (value p))⟩

theorem substitution (s : Input) (f : Linear → Linear) (p q : Point)
    (eq : ∀ a, value q (f a) = value p a) :
    atPoint (change f s) q = atPoint s p := by
  simp only [atPoint,change,Four.map,eq]

def hsq (a : Four ℝ) := a.a*a.a + 3*(a.b*a.b)
def bsq (a : Four ℝ) := a.c*a.c + 3*(a.d*a.d)

def inner4 (a b : Four ℝ) :=
  (a.a*b.a + 3*(a.b*b.b)) + (a.c*b.c + 3*(a.d*b.d))

def cross (a b : Four ℝ) := a.a*b.b - a.b*b.a
def weighted (a : Four ℝ) := 3*(a.a+a.c) + (a.b+a.d)

def direction (z : Four ℤ) (f : Four (Four ℝ)) : Four ℝ :=
  let col (j : Four ℝ → ℝ) :=
    weighted ⟨z.a*j f.a,z.b*j f.b,z.c*j f.c,z.d*j f.d⟩
  ⟨col Four.a,col Four.b,col Four.c,col Four.d⟩

structure Energies where
  n : ℝ
  ordinary : ℝ
  transverse : ℝ
  along : ℝ

def energies (s : State) (z : Four ℤ) : Energies :=
  let d := s.axis
  let f := s.contrasts
  let h := hsq d
  let k := inner4 d d
  let a := weighted (f.map fun v => inner4 v v)
  let b := weighted (f.map fun v => (inner4 d v)^2)
  let c := weighted (f.map fun v => (cross d v)^2)
  let y := 3*(k*c)
  let u := direction z f
  ⟨36*(k*h*s.t^2),k*h*a-h*b-y,y,
    k*h*inner4 u u - h*(inner4 d u)^2 - 3*(k*(cross d u)^2)⟩

def readTotals {w : ℕ} (s : Totals w) (p : Point) : Energies :=
  ⟨s.n.eval p,s.ordinary.eval p,s.transverse.eval p,s.along.eval p⟩

section
variable {w d e : ℕ}
@[local simp] theorem evAdd (a b : Term w d) (p : Point) :
    (a.add b).eval p = a.eval p + b.eval p := rfl
@[local simp] theorem evSub (a b : Term w d) (p : Point) :
    (a.sub b).eval p = a.eval p - b.eval p := by
  simp [Term.sub,Term.scale,sub_eq_add_neg]
@[local simp] theorem evScale (a : Term w d) (k : ℤ) (p : Point) :
    (a.scale k).eval p = k*a.eval p := rfl
@[local simp] theorem evMul (a : Term w d) (b : Term w e) (p : Point) :
    (a.mul b).eval p = a.eval p * b.eval p := rfl
@[local simp] theorem evSq (a : Term w d) (p : Point) :
    a.sq.eval p = a.eval p ^ 2 := by rw [Term.sq,evMul,pow_two]

set_option maxHeartbeats 800000 in
theorem interpretation (w : ℕ) (s : Input) (z : Four ℤ) (p : Point) :
    readTotals (totals w s z) p = energies (atPoint s p) z := by
  simp [totals,energies,atPoint,readTotals,Four.map,dot,inner4,area,cross,
    weight,weighted,combine,direction,hsq,value,linear_eval,sq]

def orderForm (s : Input) : Term 95 6 :=
  let d := s.axis.map (linear 95)
  let a := d.a.sq.add (d.b.sq.scale 3)
  let b := d.c.sq.add (d.d.sq.scale 3)
  (b.sub a).mul (linear 95 ⟨1,1,1,1⟩).sq.sq

theorem outside (s : Input) (p : Point) (hp : p.Nonneg)
    (ok : check 95 (orderForm s).word = true) :
    hsq (atPoint s p).axis ≤ bsq (atPoint s p).axis := by
  have h := sound ((orderForm s).valid p) hp ok
  have eq : (orderForm s).eval p =
      (bsq (atPoint s p).axis - hsq (atPoint s p).axis) *
        ((p.x+p.y+(p.z+p.t))^2)^2 := by
    simp [orderForm,atPoint,Four.map,linear_eval,value,hsq,bsq,sq]
  rw [eq] at h
  obtain ⟨hx,hy,hz,ht⟩ := hp
  rcases (show 0 ≤ p.x+p.y+(p.z+p.t) by positivity).eq_or_lt with e|e
  · have a : p.x = 0 := by linarith
    have b : p.y = 0 := by linarith
    have c : p.z = 0 := by linarith
    have d : p.t = 0 := by linarith
    simp [atPoint,Four.map,hsq,bsq,value,a,b,c,d]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (by positivity))
end

def Holds (s : State) : Prop :=
  bsq s.axis < hsq s.axis →
  ∃ v : Witness,
    let a := energies s v.z
    let p : ℝ := v.p
    let q : ℝ := v.q
    let r : ℝ := v.r
    let l : ℝ := v.norm
    0 < p ∧ 0 < r ∧ r ≤ q ∧ 0 < l ∧
    (p+q+r)*(4*q*r*l*a.transverse + p*q*l*a.ordinary - p*(q-r)*a.along)
      ≤ 16*p*q*r*l*a.n

def Covered (s : Input) := ∀ p : Point, p.Nonneg → Holds (atPoint s p)

theorem leaf {s : Input} {v : Witness} (h : verify 95 s v = true) : Covered s := by
  intro p hp _
  refine ⟨v,?_⟩
  rw [← interpretation 95]
  exact verify_sound s v h p hp

inductive Edge where
  | ab | ac | ad | bc | bd | cd

def front (e : Edge) (v : Linear) : Linear :=
  match e with
  | .ab => v
  | .ac => ⟨v.a,v.c,v.b,v.d⟩
  | .ad => ⟨v.a,v.d,v.c,v.b⟩
  | .bc => ⟨v.b,v.c,v.a,v.d⟩
  | .bd => ⟨v.b,v.d,v.c,v.a⟩
  | .cd => ⟨v.c,v.d,v.a,v.b⟩

def back (e : Edge) (v : Linear) : Linear :=
  match e with
  | .ab => v
  | .ac => ⟨v.a,v.c,v.b,v.d⟩
  | .ad => ⟨v.a,v.d,v.c,v.b⟩
  | .bc => ⟨v.c,v.a,v.b,v.d⟩
  | .bd => ⟨v.d,v.a,v.c,v.b⟩
  | .cd => ⟨v.c,v.d,v.a,v.b⟩

def reorder (e : Edge) (p : Point) : Point :=
  match e with
  | .ab => p
  | .ac => ⟨p.x,p.z,p.y,p.t⟩
  | .ad => ⟨p.x,p.t,p.z,p.y⟩
  | .bc => ⟨p.y,p.z,p.x,p.t⟩
  | .bd => ⟨p.y,p.t,p.z,p.x⟩
  | .cd => ⟨p.z,p.t,p.x,p.y⟩

theorem perm (e : Edge) (p : Point) (hp : p.Nonneg) :
    (reorder e p).Nonneg ∧ ∀ v, value (reorder e p) (front e v) = value p v := by
  constructor
  · cases e <;> simp only [Point.Nonneg,reorder] at * <;> tauto
  · intro v
    cases e <;> simp only [value,front,reorder] <;> ring

theorem unperm (e : Edge) (p : Point) (hp : p.Nonneg) :
    ∃ q : Point, q.Nonneg ∧ ∀ v, value q (back e v) = value p v := by
  let q : Point := match e with
    | .ab => p
    | .ac => ⟨p.x,p.z,p.y,p.t⟩
    | .ad => ⟨p.x,p.t,p.z,p.y⟩
    | .bc => ⟨p.z,p.x,p.y,p.t⟩
    | .bd => ⟨p.t,p.x,p.z,p.y⟩
    | .cd => ⟨p.z,p.t,p.x,p.y⟩
  refine ⟨q,?_,?_⟩
  · cases e <;> simp only [Point.Nonneg,q] at * <;> tauto
  · intro v
    cases e <;> simp only [value,q,back] <;> ring

def cut (a b : ℕ) (left : Bool) (v : Linear) : Linear :=
  let m := (a : ℤ)*v.a + (b : ℤ)*v.b
  if left then ⟨m,v.b,v.c,v.d⟩ else ⟨v.a,m,v.c,v.d⟩

def split (e : Edge) (a b : ℕ) (left : Bool) (v : Linear) :=
  back e (cut a b left (front e v))

theorem cut_cover {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : Point) (hp : p.Nonneg) :
    ∃ (left : Bool) (q : Point), q.Nonneg ∧ ∀ v, value q (cut a b left v) = value p v := by
  obtain ⟨hx,hy,hz,ht⟩ := hp
  have A : (0 : ℝ) < a := by exact_mod_cast ha
  have B : (0 : ℝ) < b := by exact_mod_cast hb
  rcases le_total (p.x/a) (p.y/b) with l|r
  · refine ⟨true,⟨p.x/a,p.y-b*(p.x/a),p.z,p.t⟩,
      ⟨by positivity,sub_nonneg.mpr ?_,hz,ht⟩,?_⟩
    · rw [mul_comm]; exact (le_div_iff₀ B).mp l
    intro v
    simp [value,cut]
    field_simp
    ring
  · refine ⟨false,⟨p.x-a*(p.y/b),p.y/b,p.z,p.t⟩,
      ⟨sub_nonneg.mpr ?_,by positivity,hz,ht⟩,?_⟩
    · rw [mul_comm]; exact (le_div_iff₀ A).mp r
    intro v
    simp [value,cut]
    field_simp
    ring

theorem glue {s : Input} {e : Edge} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (l : Covered (change (split e a b true) s))
    (r : Covered (change (split e a b false) s)) : Covered s := by
  intro p hp
  obtain ⟨h1,e1⟩ := perm e p hp
  obtain ⟨side,v,h2,e2⟩ := cut_cover ha hb _ h1
  obtain ⟨q,h3,e3⟩ := unperm e v h2
  rw [← substitution s (split e a b side) p q (fun x =>
    (e3 _).trans ((e2 _).trans (e1 x)))]
  cases side
  · exact r q h3
  · exact l q h3

inductive Tree where
  | order
  | witness (code : ℕ)
  | branch (e : Edge) (a b : ℕ) (l r : Tree)

def Tree.test : Tree → Input → Bool
  | .order, s => check 95 (orderForm s).word
  | .witness v, s => verify 95 s (readWitness v)
  | .branch e a b l r, s =>
    decide (0 < a) && decide (0 < b) &&
    l.test (change (split e a b true) s) && r.test (change (split e a b false) s)

theorem Tree.sound {tree : Tree} {s : Input} (ok : tree.test s = true) : Covered s := by
  induction tree generalizing s with
  | order =>
    intro p hp h
    exact (outside s p hp ok).not_gt h |>.elim
  | witness v => exact leaf ok
  | branch e a b l r il ir =>
    simp only [Tree.test,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact glue ok.1.1.1 ok.1.1.2 (il ok.1.2) (ir ok.2)

end
end TriangularDuopyramid.Packed
