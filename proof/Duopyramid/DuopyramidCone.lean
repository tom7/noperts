module

public import Duopyramid.TriangularDuopyramid

/-! The cone of viewing directions hiding the first A vertex. -/
@[expose] public section
namespace TriangularDuopyramid.Cone

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "h" => Real.sqrt 3

/-- Orient the viewing line from a convex combination of the other
five vertices toward vertex zero. Normalizing the coefficients by
their sum gives the combination. -/
def Hides (u : E4) : Prop :=
  ∃ x y p q r : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
    u = x • (vertex 0 - vertex 1) + y • (vertex 0 - vertex 2) +
      p • (vertex 0 - vertex 3) + q • (vertex 0 - vertex 4) +
      r • (vertex 0 - vertex 5)

theorem criterion (a b c d : ℝ) :
    Hides (WithLp.toLp 2 ![a,b,c,d]) ↔
    h*|b| + 2*c ≤ a ∧ h*|b| - c + h*d ≤ a ∧ h*|b| - c - h*d ≤ a := by
  have hs : h^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨x,y,p,q,r,hx,hy,hp,hq,hr,e⟩
    have ea := congrArg (fun v : E4 => v 0) e
    have eb := congrArg (fun v : E4 => v 1) e
    have ec := congrArg (fun v : E4 => v 2) e
    have ed := congrArg (fun v : E4 => v 3) e
    norm_num [vertex] at ea eb ec ed
    have w : h*|b| ≤ 3*(x+y) := by
      have v : h*b = 3*(y-x) := by
        rw [eb]; ring_nf; rw [hs]; ring
      rw [← abs_of_nonneg (Real.sqrt_nonneg 3),← abs_mul,abs_le]
      constructor <;> linarith
    have wd : h*d = 3*(r-q) := by
      rw [ed]; ring_nf; rw [hs]; ring
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hp,hq,hr⟩
    let m := a-h*|b|
    refine ⟨h*(|b|-b)/6,h*(|b|+b)/6,(m-2*c)/6,(m+c-h*d)/6,(m+c+h*d)/6,
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (le_abs_self b))) (by norm_num),
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [neg_le_abs b])) (by norm_num),
      by unfold m; linarith,by unfold m; linarith,by unfold m; linarith,?_⟩
    ext i
    fin_cases i <;> norm_num [vertex,m] <;> ring_nf <;> rw [hs] <;> ring

theorem transition {r : ℝ} (hr : 0 ≤ r) :
    Hides (WithLp.toLp 2 ![1,0,r,0]) ↔ r ≤ 1/2 := by
  rw [criterion]
  norm_num
  constructor
  · rintro ⟨a,_⟩; linarith
  · intro l; constructor <;> linarith

end TriangularDuopyramid.Cone
