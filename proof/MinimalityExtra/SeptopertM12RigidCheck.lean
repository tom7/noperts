module

public import MinimalityExtra.SeptopertM12RigidData

/-!
# The kernel checks the certificates of `SeptopertM12RigidData`
-/

@[expose] public section

namespace M12Rigid

open RigidCells

theorem cells0_ok : ∀ C ∈ cells0, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (cells0.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells1_ok : ∀ C ∈ cells1, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (cells1.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells2_ok : ∀ C ∈ cells2, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (cells2.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells3_ok : ∀ C ∈ cells3, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (cells3.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells4_ok : ∀ C ∈ cells4, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (cells4.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells_ok : ∀ C ∈ cells0 ++ cells1 ++ cells2 ++ cells3 ++ cells4, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨cells0_ok, cells1_ok⟩, cells2_ok⟩, cells3_ok⟩, cells4_ok⟩

theorem extra0_ok : ∀ C ∈ extra0, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (extra0.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra1_ok : ∀ C ∈ extra1, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true := by
  have h : (extra1.all fun C => loadsOK vtx tab C && rowsOK vtx sides tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra_ok : ∀ C ∈ extra0 ++ extra1, loadsOK vtx tab C = true ∧ rowsOK vtx sides tab C = true :=
  List.forall_mem_append.2 ⟨extra0_ok, extra1_ok⟩

end M12Rigid
