module

public import MinimalityExtra.SeptopertM18RigidData

/-!
# The kernel checks the certificates of `SeptopertM18RigidData`
-/

@[expose] public section

namespace M18Rigid

open RigidCells

theorem cells_ok : ∀ C ∈ cells0 ++ cells1 ++ cells2 ++ cells3, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h0 : (cells0.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  have h1 : (cells1.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  have h2 : (cells2.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  have h3 : (cells3.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true] at h0 h1 h2 h3
  simp only [List.mem_append, or_imp, forall_and]
  exact ⟨⟨⟨⟨fun C h => (h0 C h).1, fun C h => (h1 C h).1⟩, fun C h => (h2 C h).1⟩, fun C h => (h3 C h).1⟩,
    ⟨⟨fun C h => (h0 C h).2, fun C h => (h1 C h).2⟩, fun C h => (h2 C h).2⟩, fun C h => (h3 C h).2⟩

theorem extra_ok : ∀ C ∈ extra0 ++ extra1, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h0 : (extra0.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  have h1 : (extra1.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true] at h0 h1
  simp only [List.mem_append, or_imp, forall_and]
  exact ⟨⟨fun C h => (h0 C h).1, fun C h => (h1 C h).1⟩, fun C h => (h0 C h).2, fun C h => (h1 C h).2⟩

end M18Rigid
