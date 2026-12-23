module

public import Duopyramid.DuopyramidWeighted

/-! The entire arc from the facet transition to equal inclinations. -/
@[expose] public section

namespace TriangularDuopyramid.Arc

open scoped RealInnerProductSpace Matrix
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

def left : Fin 6 → ℤ := ![-2,1,1,4,-2,-2]
def right : Fin 6 → ℤ := ![-4,2,2,4,-2,-2]
def up : Fin 6 → ℤ := ![0,1,-1,0,0,0]
def side : Fin 6 → ℤ := ![0,0,0,0,1,-1]

def coeff (f g : Fin 6 → ℤ) (a b : ℤ) (i j : Fin 6) :=
  (f i-f j)*(g i-g j) + a*(up i-up j)^2 + b*(side i-side j)^2

def three {α : Type} [Add α] (f : Fin 6 → Fin 6 → α) (i j k : Fin 6) :=
  f i j + f j k + f k i

def pure (i j k : Fin 6) : Bool :=
  decide (i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (i.val < 3 ↔ j.val < 3) ∧ (i.val < 3 ↔ k.val < 3))

set_option maxHeartbeats 2000000 in
theorem table : ∀ i j k : Fin 6,
    three (coeff left left 9 0) i j k ≤ 72 ∧
    three (coeff left right 12 6) i j k ≤ 108 ∧
    three (coeff right right 12 12) i j k ≤ (if pure i j k then 144 else 128) := by
  decide +kernel

noncomputable def edge (r : ℝ) (i j : Fin 6) :=
  let t := 2*r-1
  (1-t)^2*(coeff left left 9 0 i j : ℝ) +
    2*t*(1-t)*(coeff left right 12 6 i j : ℝ) +
    t^2*(coeff right right 12 12 i j : ℝ)

theorem interpolation {r : ℝ} (lo : 1/2 ≤ r) (hi : r ≤ 1) (i j k : Fin 6) :
    three (edge r) i j k ≤ 144*r - (if pure i j k then 0 else 16*(2*r-1)^2) := by
  obtain ⟨a,b,c⟩ := table i j k
  have cast (f : Fin 6 → Fin 6 → ℤ) (n : ℤ) (e : three f i j k ≤ n) :
      (f i j : ℝ) + f j k + f k i ≤ n := by unfold three at e; exact_mod_cast e
  have t : 0 ≤ 2*(2*r-1)*(1-(2*r-1)) :=
    mul_nonneg (by linarith) (by linarith)
  have aa := cast _ _ a
  have bb := cast _ _ b
  have cc := cast _ _ c
  norm_num only [Int.cast_ofNat] at aa bb
  dsimp only [three,edge]
  cases e : pure i j k <;> norm_num [e] at cc ⊢ <;>
    linarith only [mul_le_mul_of_nonneg_left aa (sq_nonneg (1-(2*r-1))),
    mul_le_mul_of_nonneg_left bb t,
    mul_le_mul_of_nonneg_left cc (sq_nonneg (2*r-1))]

noncomputable def X (r : ℝ) : E4 := WithLp.toLp 2 ![-r,0,1,0]
noncomputable def Y : E4 := WithLp.toLp 2 ![0,1,0,0]
noncomputable def Z : E4 := WithLp.toLp 2 ![0,0,0,1]

theorem coords (r : ℝ) (i : Fin 6) :
    2*⟪X r,vertex i⟫ = (1-(2*r-1))*(left i : ℝ) + (2*r-1)*(right i : ℝ) ∧
    ⟪Y,vertex i⟫ = Real.sqrt 3 * up i ∧ ⟪Z,vertex i⟫ = Real.sqrt 3 * side i := by
  fin_cases i <;>
    norm_num [X,Y,Z,vertex,left,right,up,side,PiLp.inner_apply,Fin.sum_univ_four] <;> ring

noncomputable def dist2 (x y z : E3) (d : ℝ) (a b : E3) :=
  (⟪x,a⟫-⟪x,b⟫)^2 + (⟪y,a⟫-⟪y,b⟫)^2 + 2*d*(⟪z,a⟫-⟪z,b⟫)^2

theorem decompose (x y z : E3) (d : ℝ) (a b c : E3) :
    weighted x y z d a b c =
    dist2 x y z d a b + dist2 x y z d b c + dist2 x y z d c a := by
  simp only [weighted,spread,radius,inner_add_right,dist2]
  ring

theorem bound {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {a r : ℝ} (axis_eq : axis R = WithLp.toLp 2 ![a,0,r*a,0])
    (lo : 1/2 ≤ r) (hi : r ≤ 1)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  have hx : ⟪axis R,X r⟫ = 0 := by
    simp [axis_eq,X,PiLp.inner_apply,Fin.sum_univ_four]
  have hy : ⟪axis R,Y⟫ = 0 := by simp [axis_eq,Y,PiLp.inner_apply,Fin.sum_univ_four]
  have hz : ⟪axis R,Z⟫ = 0 := by simp [axis_eq,Z,PiLp.inner_apply,Fin.sum_univ_four]
  let q := Real.sqrt (2*r-r^2)
  have q2 : q^2 = 2*r-r^2 := Real.sq_sqrt (by nlinarith)
  let x := view R (X r)
  let y := q • view R Y
  let z := view R Z
  let d := (2*r-1)/2
  have trace_eq : ⟪x,x⟫ + ⟪y,y⟫ + d*(⟪z,z⟫+⟪z,z⟫) = 4*r := by
    unfold x y z d
    rw [real_inner_smul_left, real_inner_smul_right,screen_inner hr hx,
        screen_inner hr hy,screen_inner hr hz]
    simp only [PiLp.inner_apply,Fin.sum_univ_four]
    norm_num [X,Y,Z]
    linarith only [q2]
  have e (i j : Fin 6) : 4*dist2 x y z d (v R i) (v R j) = edge r i j := by
    obtain ⟨xi,yi,zi⟩ := coords r i
    obtain ⟨xj,yj,zj⟩ := coords r j
    rw [mul_comm] at xi xj
    have ui := eq_div_of_mul_eq (by norm_num : (2:ℝ) ≠ 0) xi
    have uj := eq_div_of_mul_eq (by norm_num : (2:ℝ) ≠ 0) xj
    simp only [dist2,x,y,z,v,real_inner_smul_left,screen_inner hr hx,screen_inner hr hy,
      screen_inner hr hz,yi,yj,zi,zj,ui,uj]
    unfold edge coeff d
    push_cast
    ring_nf
    rw [q2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  refine Weighted.bound_general (by dsimp [d]; linarith) (by linarith) trace_eq ?_ hc
  intro i j k
  rw [decompose]
  have h := interpolation lo hi i j k
  unfold three at h
  split at h <;> linarith only [h,e i j,e j k,e k i,sq_nonneg (2*r-1)]

/-- A closed tolerance for perturbations of the arc. The pure triples
must retain their spread and each weighted squared edge can increase
by up to 4(2r−1)²/3. -/
theorem tube {R : Rot} {r : ℝ} (lo : 1/2 ≤ r) (hi : r ≤ 1)
    {x y z : E3} {d : ℝ} (hd : 0 ≤ d)
    (trace_eq : ⟪x,x⟫ + ⟪y,y⟫ + d*(⟪z,z⟫+⟪z,z⟫) = 4*r)
    (same : ∀ i j k, pure i j k →
      weighted x y z d (v R i) (v R j) (v R k) ≤ 36*r)
    (cost : ∀ i j, dist2 x y z d (v R i) (v R j) ≤ edge r i j / 4 + 4*(2*r-1)^2/3)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  refine Weighted.bound_general hd (by linarith) trace_eq ?_ hc
  intro i j k
  by_cases h : pure i j k
  · linarith only [same i j k h]
  have e := interpolation lo hi i j k
  simp [h,three] at e
  rw [decompose]
  linarith only [e,cost i j,cost j k,cost k i]

end TriangularDuopyramid.Arc
