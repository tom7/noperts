module

public import MinimalityExtra.SeptopertClassicRigidData

/-!
# Septopert Classic: the kernel checks the certificates of the cells
-/

@[expose] public section

namespace ClassicRigid

open RigidCells

theorem cells0_ok : ∀ C ∈ cells0, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells0.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells1_ok : ∀ C ∈ cells1, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells1.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells2_ok : ∀ C ∈ cells2, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells2.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells3_ok : ∀ C ∈ cells3, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells3.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra0_ok : ∀ C ∈ extra0, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra0.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra1_ok : ∀ C ∈ extra1, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra1.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra2_ok : ∀ C ∈ extra2, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra2.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra3_ok : ∀ C ∈ extra3, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra3.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells_ok : ∀ C ∈ cells0 ++ cells1 ++ cells2 ++ cells3, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨cells0_ok, cells1_ok⟩, cells2_ok⟩, cells3_ok⟩

theorem extra_ok : ∀ C ∈ extra0 ++ extra1 ++ extra2 ++ extra3, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨extra0_ok, extra1_ok⟩, extra2_ok⟩, extra3_ok⟩

end ClassicRigid
