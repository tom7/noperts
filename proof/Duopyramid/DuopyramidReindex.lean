module
public import Duopyramid.DuopyramidMasks

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

def Block (e : I ≃ I) := ∀ i, (e i).val < 3 ↔ i.val < 3
def Flip (e : I ≃ I) := ∀ i, (e i).val < 3 ↔ ¬ i.val < 3

theorem halves {e : I ≃ I} (h : Block e ∨ Flip e) (x : Scores) :
    let a := x 0+x 1+x 2
    let b := x 3+x 4+x 5
    let c := x (e 0)+x (e 1)+x (e 2)
    let d := x (e 3)+x (e 4)+x (e 5)
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have tot := e.sum_comp x
  have fst := e.sum_comp (fun i => if i.val < 3 then x i else 0)
  rw [Fin.sum_univ_six,Fin.sum_univ_six] at tot fst
  rcases h with h|h
  · left
    simp [h _] at fst
    constructor <;> linarith
  · right
    simp [h _] at fst
    constructor <;> linarith

def re (e : I ≃ I) (Y : Columns) : Columns := fun k i => Y k (e i)
theorem probe_re {e : I ≃ I} (h : Block e ∨ Flip e) {Y : Columns} (p : Probe Y) :
    Probe (re e Y) := by
  constructor
  · intro k
    unfold Balanced re
    rcases halves h (Y k) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    exacts [p.1 k,(p.1 k).symm]
  · intro k l
    exact (e.sum_comp (fun i => Y k i * Y l i)).trans (p.2 k l)

theorem frame_re {e : I ≃ I} (h : Block e) {Y : Columns} (p : Frame Y) :
    Frame (re e Y) := by
  refine ⟨probe_re (.inl h) p.probe,?_,?_⟩
  · have z (i : I) (hi : ¬ i.val < 3) : re e Y 1 i = 0 := by
      have hn := mt (h i).mp hi
      have eq : e i = 3 ∨ e i = 4 ∨ e i = 5 := by revert hn; generalize e i = j; fin_cases j <;> decide
      unfold re
      rcases eq with a|a|a <;> rw [a]
      exacts [p.transverse.1,p.transverse.2.1,p.transverse.2.2]
    exact ⟨z _ (by decide),z _ (by decide),z _ (by decide)⟩
  · have eq (k) : left (re e Y k) = left (Y k) := by
      have f := e.sum_comp (fun i => if i.val < 3 then Y k i ^ 2 else 0)
      simpa [Fin.sum_univ_six,h _,left,re] using f
    simpa only [load,eq] using (show load Y < 9 from p.tilt)

theorem pay_re {e : I ≃ I} (h : Block e ∨ Flip e) {X : Columns} (p : Pay (re e X)) :
    Pay X := by
  intro U hu
  have eq (k) : EdgeOn.dot (re e U k) (centered (re e X) k) =
      EdgeOn.dot (U k) (centered X k) := by
    unfold centered EdgeOn.center shift EdgeOn.dot re
    rw [e.sum_comp (X k)]
    exact e.sum_comp (fun i => U k i * (X k i - (∑ j, X k j)/6))
  simpa only [eq] using p _ (probe_re h hu)

def reorder (e f : I ≃ I) (w : Rows) : Rows := fun ij => w (e ij.1,f ij.2)
theorem image_re (e f : I ≃ I) (Y : Columns) (w : Rows) :
    imageRows (re f Y) (reorder e f w) = re e (imageRows Y w) := by
  funext k i
  exact f.sum_comp (fun j => w (e i,j)*Y k j)

theorem feasible_iff (Y : Columns) (w : Rows) : Feasible Y w ↔
    (∀ i, ∑ j, w (i,j) = 1) ∧ ∀ k, difference (imageRows Y w k) = 0 := by
  simp [Feasible,constraints,Prod.ext_iff,funext_iff,imageRows,applyRows]

theorem feas_re {e : I ≃ I} (h : Block e ∨ Flip e) (f : I ≃ I) (Y : Columns) (w : Rows) :
    Feasible (re f Y) (reorder e f w) ↔ Feasible Y w := by
  rw [feasible_iff,feasible_iff,image_re]
  apply and_congr
  · have eq (i) : ∑ j, reorder e f w (i,j) = ∑ j, w (e i,j) :=
      f.sum_comp (fun j => w (e i,j))
    simp only [eq]
    exact ⟨fun p i => by simpa using p (e.symm i),fun p i => p _⟩
  · apply forall_congr'
    intro k
    simp only [difference,LinearMap.coe_mk,AddHom.coe_mk,re]
    rcases halves h (imageRows Y w k) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    rw [sub_eq_zero,sub_eq_zero,eq_comm]


theorem Bad.move {m n : I → ℕ} (b : Bad m) {e f : I ≃ I}
    (he : Block e ∨ Flip e) (hf : Block f)
    (mn : ∀ i, Enum.Mask (n i)) (cnt : ∀ i, Enum.pop (n i) = Enum.pop (m (e i)))
    (eq : ∀ i j, bit (n i) j = bit (m (e i)) (f j)) : Bad n := by
  obtain ⟨Y,w,hy,hw,pos,ok,uniq,fail⟩ := b.witness
  have supp (v) : Supported n (reorder e f v) ↔ Supported m v := by
    simp only [Supported,reorder,eq]
    constructor
    · intro h i j
      simpa using h (e.symm i) (f.symm j)
    exact fun h i j => h _ _
  refine ⟨mn,by simp only [cnt]; exact (e.sum_comp (fun i => Enum.pop (m i))).trans b.count,
    _,_,frame_re hf hy,(supp w).mpr hw,fun _ => pos _,(feas_re he f Y w).mpr ok,?_,?_⟩
  · intro v
    have sur : Function.Surjective (reorder e f) := by
      intro x
      exact ⟨reorder e.symm f.symm x,by ext ⟨i,j⟩; simp [reorder]⟩
    obtain ⟨v,rfl⟩ := sur v
    rw [supp,feas_re he]
    exact fun s h => congrArg _ (uniq v s h)
  · rw [image_re]
    exact fun p => fail (pay_re he p)

theorem Bad.rows {m : I → ℕ} (b : Bad m) {e : I ≃ I} (he : Block e ∨ Flip e) :
    Bad (fun i => m (e i)) :=
  b.move he (f := Equiv.refl _) (fun _ => Iff.rfl) (fun _ => b.masks _) (fun _ => rfl) (fun _ _ => rfl)

end
end TriangularDuopyramid.Wiring
