module
public import Duopyramid.DuopyramidPairs
@[expose] public section
namespace TriangularDuopyramid.Wiring
open Nuclear EdgeOn Packed
noncomputable section

theorem match_fibers {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (g : β → γ)
    (counts : ∀ j, Fintype.card {i // f i = j} = Fintype.card {i // g i = j}) :
    ∃ e : α ≃ β, ∀ i, g (e i) = f i := by
  let p (j) := Fintype.equivOfCardEq (counts j)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (p (f i) ⟨i,rfl⟩).property

theorem card_label (code : ℕ) (l : I → I) (eq : ∀ i, (l i).val = digit code i) (j : I) :
    Fintype.card {i // l (lo i) = j} = Static.count code j 0 ∧
    Fintype.card {i // l (hi i) = j} = Static.count code j 3 ∧
    Fintype.card {i // l i = j} = Static.count code j 0 + Static.count code j 3 := by
  have count (n) : Static.count code j n =
      (if digit code n = j then 1 else 0) + (if digit code (n+1) = j then 1 else 0) +
      (if digit code (n+2) = j then 1 else 0) := by
    simp [Static.count,List.range_succ]
    split_ifs <;> simp_all
  simp only [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_three,
    Fin.sum_univ_six,count,Fin.ext_iff,eq]
  exact ⟨rfl,rfl,by simp [add_assoc]⟩

def Pay (X : Columns) := ∀ U, Probe U →
  EdgeOn.dot (U 0) (centered X 0) + 2*EdgeOn.dot (U 1) (centered X 1) +
    EdgeOn.dot (U 2) (centered X 2) ≤ 24

theorem label_pay {Y X : Columns} (h : Frame Y) {code : ℕ} (l : I → I)
    (eq : ∀ i, (l i).val = digit code i)
    (val : ∀ k i, X k i = Y k (l i))
    (hc : Static.original code = true ∨ Static.repeated code = true) : Pay X := by
  intro U hu
  rcases hc with orig|rep
  · have c (j : I) : Fintype.card {i // l i = j} = Fintype.card {i // (id : I → I) i = j} := by
      rw [(card_label code l eq j).2.2]
      have e := List.all_eq_true.mp orig j.val (List.mem_range.mpr j.isLt)
      simpa [Fintype.card_subtype] using e
    obtain ⟨e,he⟩ := match_fibers l id c
    have en (k) : energy (centered X k) ≤ 6 := by
      have a : energy (X k) = 6 := by
        rw [← unit_energy h.probe k]
        unfold energy
        rw [← e.sum_comp (fun i => Y k i ^ 2)]
        simp only [val,show ∀ i, e i = l i from he]
      have v := variance (X k)
      unfold centered
      nlinarith [sq_nonneg (∑ i, X k i)]
    exact EdgeOn.dual hu (Or.inl (by linarith [en 0,en 1,en 2]))
  · have c (j : I) : Fintype.card {i // l (lo i) = j} = Fintype.card {i // l (hi i) = j} := by
      rw [(card_label code l eq j).1,(card_label code l eq j).2.1]
      exact beq_iff_eq.mp (List.all_eq_true.mp rep j.val (List.mem_range.mpr j.isLt))
    obtain ⟨e,he⟩ := match_fibers (fun i => l (lo i)) (fun i => l (hi i)) c
    have same (k i) : X k (hi (e i)) = X k (lo i) := by rw [val,val,he]
    apply pair_dual hu e _ (pair_budget h e same (fun i => l (lo i)) (fun k i => val k _))
    intro k i
    simp only [centered,center,shift,same]

theorem scaled {p : Linear} (hp : 0 < p.a) (s : ℕ) (i : I) (k : ℕ) :
    value (Static.normalize p) (row s i k) * (p.a:ℝ) = Static.vector s p i k := by
  have pos : (0:ℝ) < p.a := by exact_mod_cast hp
  simp [value,Static.normalize,Static.vector,Static.applyZ]
  field_simp
  ring

theorem labels_pay {s code : ℕ} {p : Linear} (hp : 0 < p.a) (hl : Static.labels s p code = true)
    (hc : Static.original code = true ∨ Static.repeated code = true)
    {Y : Columns} (h : Frame Y) : Pay (screen Y s (Static.normalize p)) := by
  have e (i : I) := List.all_eq_true.mp hl i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at e
  let l (i : I) : I := ⟨digit code i,(e i).1⟩
  apply label_pay h l (fun _ => rfl) _ hc
  intro k i
  have v (j : ℕ) (hj : j < 4) :
      value (Static.normalize p) (row s i j) = coordinate (l i) j := by
    apply mul_right_cancel₀ (show (p.a:ℝ) ≠ 0 by exact_mod_cast hp.ne')
    rw [scaled hp,(e i).2 j (List.mem_range.mpr hj),Int.cast_mul,mul_comm]
  have u : raw s (Static.normalize p) i = vert (l i) := by
    simp only [raw,coords,Four.map,vert,v 0 (by decide),v 1 (by decide),
      v 2 (by decide),v 3 (by decide)]
  rw [screen,u,eval_vert (h.probe.1 _)]

end
end TriangularDuopyramid.Wiring
