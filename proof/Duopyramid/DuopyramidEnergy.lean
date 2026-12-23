module
public import Duopyramid.DuopyramidFixed
@[expose] public section
namespace TriangularDuopyramid.Wiring
open Nuclear EdgeOn Packed
noncomputable section

def vec (s : ℕ) (p : Linear) (k : ℕ) : Scores :=
  fun i => (Static.vector s p i.val k : ℝ)

theorem cov (s : ℕ) (p : Linear) (i j : ℕ) :
    (Static.gram s p i j : ℝ) = 6 * EdgeOn.dot (center (vec s p i)) (center (vec s p j)) := by
  simp [Static.gram,EdgeOn.dot,Fin.sum_univ_six,center,shift,vec,List.range_succ]
  ring

def centeredVec (s : ℕ) (p : Linear) (i : I) : V :=
  ⟨center (vec s p 0) i,center (vec s p 1) i,center (vec s p 2) i,center (vec s p 3) i⟩

theorem eval_center (s : ℕ) {p : Linear} (hp : 0 < p.a) (Y : Columns) (k : J) (i : I) :
    ev (Y k) (centeredVec s p i) =
      centered (screen Y s (Static.normalize p)) k i * p.a := by
  have eq (j : I) (m : ℕ) : vec s p m j =
      value (Static.normalize p) (row s j m)*p.a := (scaled hp _ _ _).symm
  simp only [ev,centered,center,shift,screen,centeredVec,inner4,raw,coords,Four.map,eq,
    Fin.sum_univ_six]
  ring

theorem trace_bound {s : ℕ} {p : Linear} (hp : 0 < p.a) {Y : Columns} (h : Frame Y) :
    let g (i j) := (Static.gram s p i j : ℝ)
    6*(p.a:ℝ)^2 * total (centered (screen Y s (Static.normalize p))) ≤
      g 0 0 + 3*g 1 1 + g 2 2 + 3*g 3 3 := by
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    proj_le h.probe (centeredVec s p i)
  simp only [projected,eval_center s hp,mul_pow] at le
  simp only [size,inner4,centeredVec,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum] at le
  simp only [cov,total,energy,EdgeOn.dot,sq]
  simp only [sq] at le
  linarith only [le]

theorem exceptional {s : ℕ} {p : Linear} (hp : 0 < p.a) {Y : Columns} (h : Frame Y)
    (test : Static.energyTest s p) : Pay (screen Y s (Static.normalize p)) := by
  let a := pull (Y 1)
  have c : a.c = 0 := by simp [a,pull,h.transverse.1]
  have d : a.d = 0 := by simp [a,pull,h.transverse.2.1,h.transverse.2.2]
  have r : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have unit : a.a^2 + (√3*a.b)^2 = 1 := by
    have e : inner4 a a = 1 := by simpa using ortho h.probe 1 1
    simp [inner4,c,d] at e
    rw [mul_pow,r]; linarith
  let X := centered (screen Y s (Static.normalize p))
  have t := Static.energy_bound test _ _ unit
  have u := trace_bound hp h (s := s)
  have b : 6*(p.a:ℝ)^2*energy (X 1) =
      a.a^2 * (Static.gram s p 0 0 : ℝ) +
      2*a.a*(√3*a.b)*√3*(Static.gram s p 0 1 : ℝ) +
      (√3*a.b)^2*3*(Static.gram s p 1 1 : ℝ) := by
    have e (i) : X 1 i * p.a =
        a.a * center (vec s p 0) i + 3*(a.b * center (vec s p 1) i) := by
      rw [show X 1 i * p.a = _ from (eval_center s hp Y 1 i).symm]
      change inner4 a _ = _
      simp [inner4,c,d,centeredVec]
    simp only [cov,EdgeOn.dot,energy,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 6*(p.a:ℝ)^2*X 1 i^2 = 6*(X 1 i * p.a)^2 by ring,e]
    ring_nf
    rw [r]
    ring
  have cap : total X + energy (X 1) ≤ 24 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 6*(p.a:ℝ)^2 by positivity)
    change 6*(p.a:ℝ)^2 * total X ≤ _ at u
    dsimp only at t
    linarith only [b,t,u]
  intro U hu
  exact EdgeOn.dual hu (Or.inl (by unfold total at cap; unfold X at cap; linarith only [cap]))

theorem account_pay {Y : Columns} (h : Frame Y) {s : ℕ} (done : Accounted s)
    {p : Point} (inside : Static.Inside s p) (rigid : Static.Rigid s p)
    (bal : ∀ k, difference (screen Y s p k) = 0) :
    Pay (screen Y s p) := by
  rcases done p inside rigid with ⟨ne,holds⟩|⟨u,pos,rfl,_,cl⟩
  · have null (k) : ev (Y k) (atPoint (box s) p).axis = 0 :=
      (discrepancy Y s p k).trans (bal k)
    have hd := axis_pos ne p inside.1
    intro U hu
    apply holds.dual (strict_axis h _ hd null) hu
    intro v _
    have g := geometry h _ (by simp [atPoint,box,value,inside.1]) hd null _ bal
      (contrast Y s p) v
    exact ⟨testDir v.z,_,g.1,dir_norm v,g.2⟩
  · rcases cl with ⟨code,hl,hc⟩|test
    · exact labels_pay pos hl hc h
    · exact exceptional pos h test

end
end TriangularDuopyramid.Wiring
