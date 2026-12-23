module

public import Duopyramid.DuopyramidTree

/-! Triangulate the product of row simplices by sorting the three
cumulative weights. Generate each starting cone from the vertex labels. -/
@[expose] public section
namespace TriangularDuopyramid.Packed

noncomputable section

/-- Six initial labels, three weakly increasing row numbers and the
three successive labels in those rows. Low three-bit field first. -/
def digit (s i : ℕ) := (s >>> (3*i)) &&& 7

def coordinate (j k : ℕ) : ℤ :=
  if j/3 = k/2 then
    if k%2 = 0 then (if j%3 = 0 then 2 else -1)
    else if j%3 = 0 then 0 else if j%3 = 1 then 1 else -1
  else 0

def inc (s i k r : ℕ) : ℤ :=
  if digit s (6+r) = i then
    let prev := if r > 0 && digit s (5+r) == i then digit s (8+r) else digit s i
    coordinate (digit s (9+r)) k - coordinate prev k
  else 0

def row (s i k : ℕ) : Linear :=
  ⟨coordinate (digit s i) k,inc s i k 0,inc s i k 1,inc s i k 2⟩

def plus (x y : Linear) : Linear :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def minus (x y : Linear) : Linear :=
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

def coords (f : ℕ → Linear) : Axis := ⟨f 0,f 1,f 2,f 3⟩
def triple (s i k : ℕ) := plus (plus (row s i k) (row s (i+1) k)) (row s (i+2) k)
def first (s i : ℕ) := coords fun k => minus (row s i k) (row s (i+1) k)
def second (s i : ℕ) := coords fun k =>
  minus (plus (row s i k) (row s (i+1) k)) (plus (row s (i+2) k) (row s (i+2) k))

def box (s : ℕ) : Input :=
  ⟨⟨1,0,0,0⟩,coords (fun k => minus (triple s 0 k) (triple s 3 k)),
   ⟨first s 0,second s 0,first s 3,second s 3⟩⟩

/-- x,y,z are the masses after each of the three breakpoints.
A repeated row imposes an order on its consecutive masses. -/
def Good (s : ℕ) :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    (digit s 6 = digit s 7 → y ≤ x) → (digit s 7 = digit s 8 → z ≤ y) →
    Holds (atPoint (box s) ⟨1,x,y,z⟩)

inductive Order where
  | xyz | xzy | yxz | yzx | zxy | zyx

def staircase (v : Linear) (i j : ℤ) : Linear :=
  ⟨v.a,v.a+i,v.a+i+j,v.a+v.b+v.c+v.d⟩

def path (o : Order) (v : Linear) : Linear :=
  match o with
  | .xyz => staircase v v.b v.c
  | .xzy => staircase v v.b v.d
  | .yxz => staircase v v.c v.b
  | .yzx => staircase v v.c v.d
  | .zxy => staircase v v.d v.b
  | .zyx => staircase v v.d v.c

def sorted (o : Order) (x y z : ℝ) : Point :=
  let gaps (a b c : ℝ) : Point := ⟨1-a,a-b,b-c,c⟩
  match o with
  | .xyz => gaps x y z
  | .xzy => gaps x z y
  | .yxz => gaps y x z
  | .yzx => gaps y z x
  | .zxy => gaps z x y
  | .zyx => gaps z y x

theorem path_eq (o : Order) (x y z : ℝ) (v : Linear) :
    value (sorted o x y z) (path o v) = value ⟨1,x,y,z⟩ v := by
  cases o <;> simp [sorted,value,path,staircase] <;> ring

structure Forest where
  xyz : Tree
  xzy : Tree
  yxz : Tree
  yzx : Tree
  zxy : Tree
  zyx : Tree

def Forest.test (f : Forest) (s : ℕ) :=
  let b := box s
  let xy := digit s 6 == digit s 7
  let yz := digit s 7 == digit s 8
  f.xyz.test (change (path .xyz) b) &&
  (yz || f.xzy.test (change (path .xzy) b)) &&
  (xy || f.yxz.test (change (path .yxz) b)) &&
  (xy || f.yzx.test (change (path .yzx) b)) &&
  (yz || f.zxy.test (change (path .zxy) b)) &&
  (xy || yz || f.zyx.test (change (path .zyx) b))

theorem Forest.sound {s : ℕ} {f : Forest} (ok : f.test s = true) : Good s := by
  simp only [Forest.test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨abc,acb⟩,bac⟩,bca⟩,cab⟩,cba⟩ := ok
  intro x y z x0 x1 y0 y1 z0 z1 xy yz
  have usePath (o : Order) {t : Tree} (ht : t.test (change (path o) (box s)) = true)
      (hp : (sorted o x y z).Nonneg) : Holds (atPoint (box s) ⟨1,x,y,z⟩) := by
    rw [← substitution _ _ _ _ (path_eq o x y z)]
    exact Tree.sound ht _ hp
  rcases le_or_gt y x with a|a
  · rcases le_or_gt z y with b|b
    · apply usePath .xyz abc
      simp only [sorted,Point.Nonneg]; exact ⟨by linarith,by linarith,by linarith,z0⟩
    have neq : digit s 7 ≠ digit s 8 := fun h => b.not_ge (yz h)
    rcases le_or_gt z x with c|c
    · apply usePath .xzy (acb.resolve_left neq)
      simp only [sorted,Point.Nonneg]; exact ⟨by linarith,by linarith,by linarith,y0⟩
    · apply usePath .zxy (cab.resolve_left neq)
      simp only [sorted,Point.Nonneg]; exact ⟨by linarith,by linarith,by linarith,y0⟩
  · have neq : digit s 6 ≠ digit s 7 := fun h => a.not_ge (xy h)
    rcases le_or_gt z x with b|b
    · apply usePath .yxz (bac.resolve_left neq)
      simp only [sorted,Point.Nonneg]; exact ⟨by linarith,by linarith,by linarith,z0⟩
    rcases le_or_gt z y with c|c
    · apply usePath .yzx (bca.resolve_left neq)
      simp only [sorted,Point.Nonneg]; exact ⟨by linarith,by linarith,by linarith,x0⟩
    · apply usePath .zyx (cba.resolve_left (by rintro (h|h); exact neq h; exact c.not_ge (yz h)))
      simp only [sorted,Point.Nonneg]; exact ⟨by linarith,by linarith,by linarith,x0⟩

end
end TriangularDuopyramid.Packed
