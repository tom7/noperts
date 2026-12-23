module
public import Duopyramid.DuopyramidEnergy

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

theorem pad {α E : Type} [Fintype α] [DecidableEq α] [AddCommGroup E] [Module ℝ E]
    (A : (α → ℝ) →ₗ[ℝ] E) (onto : Function.Surjective A)
    (s : Finset α) (hi : Function.Injective (restricted A s)) :
    ∃ t : Finset α, s ⊆ t ∧ t.card = Module.finrank ℝ E ∧
      ∀ w : α → ℝ, (∀ i, i ∉ t → w i = 0) → A w = 0 → w = 0 := by
  classical
  let v (i : α) := A (Pi.single i 1)
  have rep (w : α → ℝ) : ∑ i, w i • v i = A w := by
    simp only [v, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have li : LinearIndepOn ℝ v (↑s : Set α) := by
    change LinearIndependent ℝ (fun i : ↥s => v i)
    rw [Fintype.linearIndependent_iff]
    intro x hx i
    have eq : restricted A s x = 0 := by
      change A (fun j => if h : j ∈ s then x ⟨j,h⟩ else 0) = 0
      rw [← rep, ← Fintype.sum_subtype_add_sum_subtype (· ∈ s)]
      have hn (i : ↥(↑s : Set α)ᶜ) : i.val ∉ s := i.property
      simp only [dite_eq_left (Subtype.property _),dite_eq_right (hn _),zero_smul,Finset.sum_const_zero,add_zero]
      convert hx using 2
      congr 1
      exact Subsingleton.elim _ _
    exact congrFun (hi (eq.trans (map_zero _).symm)) i
  have sub := Set.subset_univ (↑s : Set α)
  let T := li.extend sub
  have lin : LinearIndependent ℝ (fun i : T => v i) := li.linearIndepOn_extend sub
  have span : ⊤ ≤ Submodule.span ℝ (Set.range fun i : T => v i) := by
    rw [← Set.image_eq_range, li.span_image_extend_eq_span_image sub, Set.image_univ]
    intro y _
    obtain ⟨w,rfl⟩ := onto y
    rw [← rep]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨T.toFinset,fun i h => Set.mem_toFinset.mpr (li.subset_extend sub h),
    (Set.toFinset_card T).trans (Module.finrank_eq_card_basis (Module.Basis.mk lin span)).symm,?_⟩
  intro w hw ha
  rw [← rep, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at ha
  have hz (i : ↥Tᶜ) : w i = 0 := hw i (by rw [Set.mem_toFinset]; exact i.property)
  simp only [hz,zero_smul,Finset.sum_const_zero,add_zero] at ha
  ext i
  by_cases h : i ∈ T
  · exact Fintype.linearIndependent_iff.mp lin (fun j => w j) ha ⟨i,h⟩
  · exact hw i (by simpa)

theorem onto {Y : Columns} (h : Probe Y) : Function.Surjective (constraints Y) := by
  rintro ⟨r,u⟩
  have zero (k) : ∑ i, Y k i = 0 := by
    rw [Fin.sum_univ_six]
    linarith [(h.1 k).1,(h.1 k).2]
  let w : Rows := fun ij => r ij.1 / 6 +
    ∑ k, ((if ij.1 = 0 then u k / 6 else 0) * Y k ij.2)
  have eq (l i) : applyRows (Y l) w i = if i = 0 then u l else 0 := by
    change ∑ j, w (i,j) * Y l j = _
    simp only [w,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,zero,mul_zero,
      Finset.sum_mul,mul_assoc,zero_add]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,h.2]
  refine ⟨w,Prod.ext ?_ (funext fun l => ?_)⟩
  · ext i
    change ∑ j, w (i,j) * 1 = r i
    simp only [w,mul_one,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j k => (if i = 0 then u k / 6 else 0) * Y k j)]
    simp [← Finset.mul_sum,zero]
    ring
  · change difference (applyRows (Y l) w) = u l
    simp [difference,eq]

end
end TriangularDuopyramid.Wiring
