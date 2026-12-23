module

public import Duopyramid.DuopyramidBox

@[expose] public section
namespace TriangularDuopyramid.Packed

abbrev Batch := List (ℕ × Forest)
noncomputable def runBatch (b : Batch) := b.all fun t => t.2.test t.1
def Proved (l : List ℕ) := ∀ s ∈ l, Good s

theorem batch_sound {b : Batch} (ok : runBatch b = true) : Proved (b.map Prod.fst) := by
  intro s hs
  obtain ⟨⟨n,f⟩,h,rfl⟩ := List.mem_map.mp hs
  exact Forest.sound (List.all_eq_true.mp ok _ h)

theorem merge {l r : List ℕ} (hl : Proved l) (hr : Proved r) : Proved (l ++ r) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (hl s) (hr s)

end TriangularDuopyramid.Packed
