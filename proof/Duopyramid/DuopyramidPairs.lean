module
public import Duopyramid.DuopyramidMoving
@[expose] public section
namespace TriangularDuopyramid.Wiring

open Nuclear EdgeOn
noncomputable section

abbrev J := Fin 3
abbrev I := Fin 6
def lo (i : J) : I := Fin.castAdd 3 i
def hi (i : J) : I := Fin.natAdd 3 i

theorem sum6 {M : Type} [AddCommMonoid M] (f : I → M) (e : J ≃ J) :
    ∑ i, f i = ∑ i : J, f (lo i) + ∑ i : J, f (hi (e i)) := by
  rw [Fin.sum_univ_add (a := 3) (b := 3), e.sum_comp (fun i => f (hi i))]
  rfl

def pairEnergy (U : Columns) (i j : J) :=
  (U 0 (lo i)+U 0 (hi j))^2 + (U 1 (lo i)+U 1 (hi j))^2 + (U 2 (lo i)+U 2 (hi j))^2

theorem pair_le {U : Columns} (hu : Probe U) (i j : J) : pairEnergy U i j ≤ 8 := by
  let v : Scores := fun k => (if lo i = k then 1 else 0) + (if hi j = k then 1 else 0) - 1/3
  have col (k) : dot (U k) v = U k (lo i) + U k (hi j) := by
    obtain ⟨a,b⟩ := hu.1 k
    have eq : ∑ i, U k i = 0 := by rw [Fin.sum_univ_six]; linarith
    simp [dot,v,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,eq]
  have en : energy v = 4/3 := by
    fin_cases i <;> fin_cases j <;> norm_num [energy,Fin.sum_univ_six,v,lo,hi,Fin.ext_iff]
  have h := bessel hu v
  rw [col,col,col,en] at h
  unfold pairEnergy
  linarith only [h]

def total (X : Columns) := energy (X 0) + energy (X 1) + energy (X 2)

theorem unit_energy {U : Columns} (hu : Probe U) (k) : energy (U k) = 6 := by
  simpa [energy,sq] using hu.2 k k

theorem pair_dual {U X : Columns} (hu : Probe U) (e : J ≃ J)
    (same : ∀ k i, X k (hi (e i)) = X k (lo i))
    (budget : 4/5*total X + 2/3*energy (X 1) ≤ 24) :
    dot (U 0) (X 0) + 2*dot (U 1) (X 1) + dot (U 2) (X 2) ≤ 24 := by
  have row (i : J) : ∑ k, 2*((U k (lo i)+U k (hi (e i)))*X k (lo i)) ≤
      5 + ∑ k, 8/5*(X k (lo i))^2 := by
    have a (k) := sq_nonneg (5*(U k (lo i)+U k (hi (e i))) - 8*X k (lo i))
    have h := pair_le hu i (e i)
    unfold pairEnergy at h
    simp only [Fin.sum_univ_three]
    linarith only [h,a 0,a 1,a 2]
  have pay (k) : dot (U k) (X k) =
      ∑ i, (U k (lo i)+U k (hi (e i)))*X k (lo i) := by
    unfold dot
    rw [sum6 _ e]
    simp [same,add_mul,Finset.sum_add_distrib]
  have en (k) : energy (X k) = 2 * ∑ i, X k (lo i)^2 := by
    unfold energy
    rw [sum6 _ e]; simp [same,two_mul]
  have all := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  rw [Finset.sum_comm, Finset.sum_add_distrib] at all
  conv_rhs at all => rhs; rw [Finset.sum_comm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← pay,Fin.sum_univ_three] at all
  have extra : 2*dot (U 1) (X 1) ≤ 9 + 2/3*energy (X 1) := by
    have h : 0 ≤ ∑ j, (3*U 1 j - 2*X 1 j)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have u := unit_energy hu 1
    simp only [dot,energy,Fin.sum_univ_six] at h u ⊢
    linarith only [h,u]
  unfold total at budget
  simp only [Fin.sum_univ_three] at en
  norm_num at all
  linarith only [all,budget,extra,en 0,en 1,en 2]

def centered (X : Columns) : Columns := fun k => center (X k)
def boundD (i j : I) : ℕ := if i=j then 0 else if i.val/3 = j.val/3 then 12 else 8
def distY (Y : Columns) (i j : I) :=
  (Y 0 i-Y 0 j)^2 + (Y 1 i-Y 1 j)^2 + (Y 2 i-Y 2 j)^2

open Packed in
def vert (i : I) : V := ⟨coordinate i 0,coordinate i 1,coordinate i 2,coordinate i 3⟩

theorem eval_vert {a : Scores} (ha : Balanced a) (i : I) : ev a (vert i) = a i := by
  obtain ⟨x,y⟩ := ha
  fin_cases i <;> norm_num [ev,vert,Packed.coordinate,Packed.inner4,pull] <;> linarith

theorem dist_le {Y : Columns} (h : Probe Y) (i j : I) : distY Y i j ≤ boundD i j := by
  let u := vert i
  let v := vert j
  let d : V := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩
  have e (k) : ev (Y k) d = Y k i - Y k j := by
    rw [← eval_vert (h.1 k) i, ← eval_vert (h.1 k) j]
    simp only [d,u,v,ev,Packed.inner4]; ring
  have b : size d = boundD i j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [size,d,u,v,vert,Packed.coordinate,Packed.inner4,boundD,Fin.ext_iff]
  have a := proj_le h d
  simp only [projected,e,b] at a
  exact a

theorem tri_cases (a b c : I) :
    boundD a b + boundD a c + boundD b c ≤ 24 ∨
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (boundD a b + boundD a c + boundD b c ≤ 28 ∨
        ({a,b,c} : Finset I) = {0,1,2} ∨ ({a,b,c} : Finset I) = {3,4,5})) := by
  revert a b c
  decide +kernel

theorem pair_budget {Y X : Columns} (h : Frame Y) (e : J ≃ J)
    (same : ∀ k i, X k (hi (e i)) = X k (lo i))
    (l : J → I) (values : ∀ k i, X k (lo i) = Y k (l i)) :
    4/5*total (centered X) + 2/3*energy (centered X 1) ≤ 24 := by
  let a := l 0
  let b := l 1
  let c := l 2
  have en (k) : energy (centered X k) = 2/3 *
      ((Y k a - Y k b)^2+(Y k a - Y k c)^2+(Y k b-Y k c)^2) := by
    have t := variance (X k)
    unfold energy at t
    rw [sum6 (fun i => X k i ^ 2) e,sum6 (X k) e] at t
    simp only [same,values,Fin.sum_univ_three] at t
    unfold centered a b c energy
    linarith only [t]
  have upper (k) : energy (centered X k) ≤ 2*(Y k a^2 + Y k b^2 + Y k c^2) := by
    rw [en]
    linarith only [sq_nonneg (Y k a+Y k b+Y k c)]
  have lim (k : ℕ) (hk : boundD a b + boundD a c + boundD b c ≤ k) :
      total (centered X) ≤ 2/3*k := by
    have hk' : (boundD a b : ℝ) + boundD a c + boundD b c ≤ k := by exact_mod_cast hk
    have d := dist_le h.probe a b
    have f := dist_le h.probe a c
    have g := dist_le h.probe b c
    unfold distY at d f g
    unfold total
    rw [en,en,en]
    linarith only [d,f,g,hk']
  have y0 : 0 ≤ energy (centered X 1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have rest : energy (centered X 1) ≤ total (centered X) := by
    unfold total
    have nn (i) : 0 ≤ energy (centered X i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [nn 0,nn 2]
  rcases tri_cases a b c with small|⟨ab,ac,bc,cases⟩
  · linarith only [lim 24 small,rest]
  have sum (k) : ∑ j ∈ ({a,b,c} : Finset I), Y k j ^ 2 =
      Y k a^2+Y k b^2+Y k c^2 := by simp [ab,ac,bc]; ring
  have ym : energy (centered X 1) ≤ 12 := by
    have le : ∑ j ∈ ({a,b,c} : Finset I), Y 1 j ^ 2 ≤ energy (Y 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [sum,unit_energy h.probe] at le
    linarith only [upper 1,le]
  rcases cases with mix|pure|pure
  · linarith only [lim 28 mix,ym]
  · have lft (k) : energy (centered X k) ≤ 2 * left (Y k) := by
      have e := upper k
      rw [← sum,pure] at e
      norm_num [left] at e ⊢
      linarith
    have t := h.tilt
    unfold load at t
    unfold total
    linarith only [t,lft 0,lft 1,lft 2,ym]
  · have u := upper 1
    rw [← sum,pure] at u
    obtain ⟨i,j,k⟩ := h.transverse
    norm_num [i,j,k] at u
    have bnd : boundD a b + boundD a c + boundD b c ≤ 36 := by
      unfold boundD; split_ifs <;> omega
    linarith only [lim 36 bnd,u]

end
end TriangularDuopyramid.Wiring
