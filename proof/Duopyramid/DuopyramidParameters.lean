module
public import Duopyramid.DuopyramidWeights

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

def pointOf (a b c : Cell) (x : Weights) : Point :=
  let z := x 1 + if b.1 = c.1 then x 2 else 0
  ⟨1,x 0 + if a.1 = b.1 then z else 0,z,x 2⟩

def weightsOf (a b c : Cell) (p : Point) : Weights :=
  ![p.y - (if a.1 = b.1 then p.z else 0),p.z - (if b.1 = c.1 then p.t else 0),p.t]

variable {m : I → ℕ} {s : ℕ} {a b c : Cell}

theorem roundtrip (p : Point) (hp : p.x = 1) :
    pointOf a b c (weightsOf a b c p) = p := by
  cases p
  simp_all [pointOf,weightsOf]

theorem Layout.inside (h : Layout m s a b c) (x : Weights)
    (pos : ∀ i, 0 ≤ x i) (sl : ∀ i, 0 ≤ slack a b c x i) :
    Static.Inside s (pointOf a b c x) := by
  obtain ⟨r,t,u,_⟩ := h.digits
  have A := sl a.1
  have B := sl b.1
  have C := sl c.1
  have X := pos 0
  have Y := pos 1
  have Z := pos 2
  simp only [slack,amount] at A B C
  simp only [Static.Inside,pointOf,r,t,u,Fin.val_inj]
  clear pos sl
  by_cases ab : a.1 = b.1 <;> by_cases bc : b.1 = c.1 <;> by_cases ac : a.1 = c.1 <;>
    simp_all [eq_comm] <;> (repeat' constructor) <;> linarith

set_option maxHeartbeats 1000000 in
theorem Layout.coord (h : Layout m s a b c) (x : Weights) (i : I) (k : ℕ) :
    value (pointOf a b c x) (row s i.val k) =
    blend m a b c x i (fun j => coordinate j k) := by
  obtain ⟨r,t,u,A,B,C⟩ := h.digits
  simp [value,row,inc,pointOf,r,t,u,A,B,C,h.start,blend,amount,Fin.val_inj]
  split_ifs <;> first | solve | ring1 | grind

theorem Layout.project (h : Layout m s a b c) (x : Weights) {Y : Columns} (hy : Probe Y) :
    screen Y s (pointOf a b c x) = imageRows Y (rebuild m a b c x) := by
  funext k i
  unfold screen raw imageRows
  rw [blend_eq]
  have e : Y k = fun j => ev (Y k) (vert j) := funext fun j => (eval_vert (hy.1 k) j).symm
  conv_rhs => rw [e]
  simp only [coords,Four.map,h.coord,ev,vert,inner4,blend]
  ring

end
end TriangularDuopyramid.Wiring
