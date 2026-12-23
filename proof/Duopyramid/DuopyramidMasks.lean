module
public import Duopyramid.DuopyramidPadding

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

open Packed.Enum (Mask pop)
def bit (n : ℕ) (j : I) := (n >>> j.val) &&& 1
def Supported (m : I → ℕ) (w : Rows) := ∀ i j, bit (m i) j ≠ 1 → w (i,j) = 0
def imageRows (Y : Columns) (w : Rows) : Columns := fun k => applyRows (Y k) w
def Feasible (Y : Columns) (w : Rows) := constraints Y w = (1,0)

structure Bad (m : I → ℕ) : Prop where
  masks : ∀ i, Mask (m i)
  count : ∑ i, pop (m i) = 9
  witness : ∃ Y w, Frame Y ∧ Supported m w ∧ (∀ i, 0 ≤ w i) ∧ Feasible Y w ∧
    (∀ v, Supported m v → Feasible Y v → v = w) ∧ ¬ Pay (imageRows Y w)

private theorem bits (f : I → Bool) : ∃ n : ℕ, n < 64 ∧ ∀ i, bit n i = (f i).toNat := by
  have test : ∀ a b c d e f : Bool, ∃ n : Fin 64, ∀ i : I,
      bit n i = (![a,b,c,d,e,f] i).toNat := by decide +kernel
  obtain ⟨n,h⟩ := test (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  exact ⟨n,n.isLt,fun i => by rw [h]; fin_cases i <;> rfl⟩

theorem bad_of_failure {Y : Columns} (frame : Frame Y) (w : Rows)
    (pos : ∀ i, 0 ≤ w i) (feas : Feasible Y w)
    (inj : Function.Injective (restricted (constraints Y) (support w)))
    (fail : ¬ Pay (imageRows Y w)) : ∃ m, Bad m := by
  obtain ⟨t,sub,card,ind⟩ := pad _ (onto frame.probe) _ inj
  simp [Module.finrank_prod] at card
  choose m bound eq using fun i : I => bits (fun j => decide ((i,j) ∈ t))
  have mem (i j : I) : bit (m i) j = 1 ↔ (i,j) ∈ t := by simp [eq]
  have out (ij) (h : ij ∉ t) : w ij = 0 :=
    le_antisymm (le_of_not_gt (fun p => h (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)))) (pos ij)
  refine ⟨m,fun i => ⟨?_,bound i⟩,?_,Y,w,frame,fun i j h => out _ (mt (mem i j).mpr h),
    pos,feas,?_,fail⟩
  · by_contra! hn
    have z : m i = 0 := by omega
    have e (j : I) : w (i,j) = 0 := out _ (by rw [← mem,z]; simp [bit])
    have r : ∑ j, w (i,j)*1 = 1 := congrFun (congrArg Prod.fst feas) i
    simp [e] at r
  · have pc (i) : pop (m i) = ∑ j : I, bit (m i) j := by rw [Fin.sum_univ_six]; rfl
    have cnt : t.card = ∑ ij : I × I, if ij ∈ t then 1 else 0 := by simp
    rw [← card,cnt,Fintype.sum_prod_type]
    simp [pc,eq,Bool.toNat]
  · intro v hv fv
    apply sub_eq_zero.mp
    apply ind
    · rintro ⟨i,j⟩ hn
      simp [out _ hn,hv i j (mt (mem i j).mp hn)]
    · exact (map_sub _ _ _).trans (sub_eq_zero.mpr (fv.trans feas.symm))

end
end TriangularDuopyramid.Wiring
