module

public import Duopyramid.DuopyramidNuclear

/-! The two triangle covariances have complementary spectra. -/
@[expose] public section

namespace TriangularDuopyramid.Covariance

open Nuclear

/-- Symmetric three by three matrix, diagonal first. -/
structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

noncomputable def tr (X : Block) := X.a + X.b + X.c
noncomputable def area (X : Block) :=
  X.a*X.b + X.b*X.c + X.c*X.a - X.d^2 - X.e^2 - X.f^2
noncomputable def det (X : Block) :=
  X.a*X.b*X.c + 2*X.d*X.e*X.f - X.a*X.d^2 - X.b*X.e^2 - X.c*X.f^2
noncomputable def shiftBy (t : ℝ) (X : Block) : Block :=
  ⟨t-X.a,t-X.b,t-X.c,-X.d,-X.e,-X.f⟩

noncomputable def gram (U : Columns) (i j k : Fin 6) : Block :=
  let g := fun r s => (U r i*U s i + U r j*U s j + U r k*U s k)/6
  ⟨g 0 0,g 1 1,g 2 2,g 1 2,g 2 0,g 0 1⟩

noncomputable def wedge (U : Columns) (i j : Fin 6) (r s : Fin 3) :=
  U r i*U s j - U r j*U s i

/-- For centered triples the area coefficient is one twelfth the
squared norm of the cross product of the first two points. -/
theorem centered (U : Columns) (i j k : Fin 6)
    (h : ∀ r, U r i + U r j + U r k = 0) :
    det (gram U i j k) = 0 ∧
    area (gram U i j k) =
      (wedge U i j 1 2 ^ 2 + wedge U i j 2 0 ^ 2 + wedge U i j 0 1 ^ 2)/12 := by
  have e (r) : U r k = -(U r i + U r j) := by linarith only [h r]
  constructor <;> simp only [det,area,gram,wedge,e] <;> ring

theorem complement {U : Columns} (hu : Probe U) :
    gram U 3 4 5 = shiftBy 1 (gram U 0 1 2) := by
  have e (r s) : (U r 3*U s 3 + U r 4*U s 4 + U r 5*U s 5)/6 =
      (if r = s then 1 else 0) - (U r 0*U s 0 + U r 1*U s 1 + U r 2*U s 2)/6 := by
    have g := hu.2 r s
    rw [Fin.sum_univ_six] at g
    split <;> rename_i h <;> simp [h] at g ⊢ <;> linarith
  simp [gram,shiftBy,e]

theorem factor (X : Block) (h : det X = 0) (g : det (shiftBy 1 X) = 0) :
    area X = tr X - 1 ∧
    ∀ t, det (shiftBy t X) = t*(t-1)*(t-area X) := by
  simp only [det,shiftBy] at h g
  have a : area X = tr X - 1 := by unfold area tr; linarith
  refine ⟨a,fun t => ?_⟩
  have e := congrArg (fun b => b*t^2) a
  simp only [det,shiftBy,area,tr] at e ⊢
  linarith only [e,h]

/-- Both characteristic polynomials and the sum of squared triangle
areas, in units of the original squared area 27. -/
theorem spectra {U : Columns} (hu : Probe U) :
    let X := gram U 0 1 2
    let Y := gram U 3 4 5
    area X + area Y = 1 ∧ 0 ≤ area X ∧ area X ≤ 1 ∧
    (∀ t, det (shiftBy t X) = t*(t-1)*(t-area X)) ∧
    (∀ t, det (shiftBy t Y) = t*(t-1)*(t-(1-area X))) := by
  have x := centered U 0 1 2 (fun r => (hu.1 r).1)
  have y := centered U 3 4 5 (fun r => (hu.1 r).2)
  have eq := complement hu
  have rev : gram U 0 1 2 = shiftBy 1 (gram U 3 4 5) := by
    rw [eq]; simp [shiftBy,gram]
  have fx := factor _ x.1 (by rw [← eq]; exact y.1)
  have fy := factor _ y.1 (by rw [← rev]; exact x.1)
  have sum : area (gram U 0 1 2) + area (gram U 3 4 5) = 1 := by
    rw [fx.1,fy.1,eq]
    unfold tr shiftBy
    simp only
    ring
  have nn : 0 ≤ area (gram U 3 4 5) := by rw [y.2]; positivity
  exact ⟨sum,by rw [x.2]; positivity,by linarith only [sum,nn],fx.2,
    fun t => by rw [fy.2,show area (gram U 3 4 5) = 1-area (gram U 0 1 2) by linarith only [sum]]⟩

/-- p includes the nonnegative area weight. A repeated full edge
limits every nontrivial separate-triple test of this form. -/
theorem area_limit {l h p q r : ℝ} (total : l+h = 1) (nontrivial : 0 < p)
    (nn : 0 ≤ r) (tie : l*p+q = h*p+r) (edge : 4*q/3 ≤ l*p+q) :
    h-l ≤ 3/5 := by
  apply le_of_mul_le_mul_right _ nontrivial
  linarith only [nn,tie,edge,congrArg (fun a => a*p) total]

end TriangularDuopyramid.Covariance
