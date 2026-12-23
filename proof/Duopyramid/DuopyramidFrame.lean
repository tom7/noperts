module
public import Duopyramid.DuopyramidComplete
public import Duopyramid.DuopyramidTilt

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear
open scoped Matrix
noncomputable section

abbrev V := Four ℝ
def left (a : Scores) := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
def load (Y : Columns) := left (Y 0) + left (Y 1) + left (Y 2)

structure Frame (Y : Columns) : Prop where
  probe : Probe Y
  transverse : Y 1 3 = 0 ∧ Y 1 4 = 0 ∧ Y 1 5 = 0
  tilt : load Y < 9

def pull (a : Scores) : V :=
  ⟨a 0/2,(a 1-a 2)/6,a 3/2,(a 4-a 5)/6⟩

def ev (a : Scores) (v : V) := inner4 (pull a) v
def size (v : V) := inner4 v v
def projected (Y : Columns) (v : V) := ev (Y 0) v ^ 2 + ev (Y 1) v ^ 2 + ev (Y 2) v ^ 2

theorem size_sum (v : V) : size v = hsq v + bsq v := by
  simp [inner4,size,hsq,bsq]

theorem size_pos (v : V) : 0 ≤ size v := by
  simp only [size,inner4,← sq]; positivity

theorem pull_dot {a b : Scores} (ha : Balanced a) (hb : Balanced b) :
    inner4 (pull a) (pull b) = (∑ i, a i * b i)/6 := by
  have e (c : Scores) (h : Balanced c) : c 2 = -c 0 - c 1 ∧ c 5 = -c 3 - c 4 := by
    obtain ⟨u,v⟩ := h
    constructor <;> linarith
  simp only [inner4,pull,Fin.sum_univ_six,(e a ha).1,(e a ha).2,(e b hb).1,(e b hb).2]
  ring

theorem left_eq {a : Scores} (ha : Balanced a) : left a = 6 * hsq (pull a) := by
  simp only [left,hsq,pull,show a 2 = -a 0-a 1 by linarith [ha.1]]; ring

variable {Y : Columns}

theorem ortho (h : Probe Y) (i j : Fin 3) :
    inner4 (pull (Y i)) (pull (Y j)) = if i=j then 1 else 0 := by
  rw [pull_dot (h.1 i) (h.1 j),h.2]; split <;> norm_num

def phys (v : V) : Fin 4 → ℝ := ![v.a,√3*v.b,v.c,√3*v.d]

theorem physical (u v : V) : phys u ⬝ᵥ phys v = inner4 u v := by
  simp [phys,dotProduct,Fin.sum_univ_four,inner4]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem parseval (h : Probe Y) (d : V) (hd : 0 < size d) (null : ∀ k, ev (Y k) d = 0)
    (v : V) : size d * projected Y v = size d * size v - inner4 d v ^ 2 := by
  let u := phys d
  let r := √(size d)
  have rp : 0 < r := Real.sqrt_pos.mpr hd
  have r2 : r^2 = size d := Real.sq_sqrt hd.le
  let b (i) := phys (pull (Y i))
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![b 0,b 1,b 2,r⁻¹ • u]
  have last : (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,physical]
    change r⁻¹ * (r⁻¹ * size d) = 1
    rw [← r2]; field_simp
  have h₁ (i) : b i ⬝ᵥ (r⁻¹ • u) = 0 := by
    rw [dotProduct_smul,physical]
    change r⁻¹ * ev (Y i) d = 0
    rw [null,mul_zero]
  have h₂ (i) : (r⁻¹ • u) ⬝ᵥ b i = 0 := by rw [dotProduct_comm,h₁]
  have hh (i j) : b i ⬝ᵥ b j = if i=j then 1 else 0 := by rw [physical,ortho h]
  have rm (i) : M i = ![b 0,b 1,b 2,r⁻¹ • u] i := rfl
  have mm : M * Mᵀ = 1 := by
    ext i j
    change M i ⬝ᵥ M j = _
    fin_cases i <;> fin_cases j <;>
      norm_num [rm,Matrix.one_apply,hh,h₁,h₂,last]
  have rev : Mᵀ * M = 1 := mul_eq_one_comm.mp mm
  have en : (M *ᵥ phys v) ⬝ᵥ (M *ᵥ phys v) = size v := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,
      rev,Matrix.one_mulVec,physical]; rfl
  have row : M *ᵥ phys v = ![ev (Y 0) v,ev (Y 1) v,ev (Y 2) v,r⁻¹*inner4 d v] := by
    funext i
    change M i ⬝ᵥ phys v = _
    fin_cases i <;> simp [rm,b,u,physical,ev,smul_dotProduct]
  rw [row] at en
  simp [dotProduct,Fin.sum_univ_four] at en
  unfold projected
  rw [← r2]
  field_simp at en
  linarith only [en]

theorem bessel (h : Probe Y) (v : Scores) :
    (EdgeOn.dot (Y 0) v)^2 + (EdgeOn.dot (Y 1) v)^2 + (EdgeOn.dot (Y 2) v)^2 ≤
      6 * energy v := by
  let a i := EdgeOn.dot (Y i) v
  have s : 0 ≤ ∑ j, (6*v j - ∑ i, a i * Y i j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq (j) : (6*v j - ∑ i, a i * Y i j)^2 = 36*v j^2 -
      12*(∑ i, a i * (Y i j * v j)) +
      ∑ i, ∑ k, a i * a k * (Y i j * Y k j) := by
    simp only [Fin.sum_univ_three]; ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at s
  have e₁ : (∑ j, ∑ i, a i * (Y i j * v j)) = ∑ i, a i ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,a,EdgeOn.dot,sq]
  have e₂ : (∑ j, ∑ i, ∑ k, a i * a k * (Y i j * Y k j)) = 6 * ∑ i, a i ^ 2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,h.2]; ring
  rw [e₁,e₂,Fin.sum_univ_three] at s
  unfold a at s
  unfold energy
  linarith only [s]

def embed (v : V) : Scores :=
  ![2*v.a,-v.a+3*v.b,-v.a-3*v.b,2*v.c,-v.c+3*v.d,-v.c-3*v.d]

theorem proj_le (h : Probe Y) (v : V) : projected Y v ≤ size v := by
  have eq (i) : EdgeOn.dot (Y i) (embed v) = 6*ev (Y i) v := by
    obtain ⟨a,b⟩ := h.1 i
    simp [EdgeOn.dot,embed,Fin.sum_univ_six,ev,pull,inner4]
    rw [show Y i 2 = -Y i 0-Y i 1 by linarith,show Y i 5 = -Y i 3-Y i 4 by linarith]
    ring
  have e : energy (embed v) = 6 * size v := by
    simp [energy,embed,size,inner4,Fin.sum_univ_six]; ring
  have b := bessel h (embed v)
  simp only [eq,e] at b
  unfold projected
  linarith only [b]

theorem strict_axis (h : Frame Y) (d : V) (hd : 0 < size d) (null : ∀ k, ev (Y k) d = 0) :
    bsq d < hsq d := by
  have a := parseval h.probe d hd null ⟨1,0,0,0⟩
  have b := parseval h.probe d hd null ⟨0,1,0,0⟩
  have e : load Y * size d = 6*(2*size d - hsq d) := by
    simp only [load,left_eq (h.probe.1 _),hsq]
    simp only [projected,ev,size,inner4] at a b ⊢
    linarith only [a,b]
  linarith only [size_sum d,e,mul_lt_mul_of_pos_right h.tilt hd]

theorem y_formula (h : Frame Y) (d : V) (null : ev (Y 1) d = 0) (v : V) :
    hsq d * ev (Y 1) v ^ 2 = 3 * cross d v ^ 2 := by
  have e := ortho h.probe 1 1
  obtain ⟨a,b,c⟩ := h.transverse
  simp [hsq,ev,inner4,pull,a,b,c,cross] at null e ⊢
  linear_combination (3*(d.a*v.b-d.b*v.a)^2) * e +
    (2*(d.a*v.a+3*d.b*v.b)*(Y 1 0/2*v.a + 3*((Y 1 1-Y 1 2)/6*v.b)) -
      (v.a^2+3*v.b^2)*(Y 1 0/2*d.a + 3*((Y 1 1-Y 1 2)/6*d.b)))*null

end
end TriangularDuopyramid.Wiring
