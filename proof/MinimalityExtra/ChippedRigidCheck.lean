module

public import MinimalityExtra.ChippedRigidData

/-!
# The kernel checks the certificates of `ChippedRigidData`
-/

@[expose] public section

namespace ChippedRigid

open MinimalityExtra.NearCover RigidCells

/-- Three times the edges at the apex. -/
def ed : Fin 3 → V3 := ![(-1, 2, 2), (2, -1, 2), (2, 2, -1)]

theorem cells0_ok : ∀ C ∈ cells0, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells0.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells1_ok : ∀ C ∈ cells1, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells1.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells2_ok : ∀ C ∈ cells2, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (cells2.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem cells_ok : ∀ C ∈ cells0 ++ cells1 ++ cells2, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨cells0_ok, cells1_ok⟩, cells2_ok⟩

theorem extra0_ok : ∀ C ∈ extra0, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra0.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra1_ok : ∀ C ∈ extra1, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra1.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra2_ok : ∀ C ∈ extra2, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true := by
  have h : (extra2.all fun C => loadsOK vtx tab C && rowsOK vtx [] tab C) = true := by decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true] using h

theorem extra_ok : ∀ C ∈ extra0 ++ extra1 ++ extra2, loadsOK vtx tab C = true ∧ rowsOK vtx [] tab C = true :=
  List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨extra0_ok, extra1_ok⟩, extra2_ok⟩

def eA : V3 := (-25, 48, 115)

theorem edgeA_ok : edgesOK vtx tab eA [42, 77, 161, 308] 9 11 (2109, 1120, -9) (623, -550, 365) edgeA = true := by decide +kernel

def eB : V3 := (-6, 8, 21)

theorem edgeB_ok : edgesOK vtx tab eB [90, 990, 2430] 7 9 (379, 216, 26) (457, -429, 294) edgeB = true := by decide +kernel

def eC : V3 := (-3, 4, 5)

theorem edgeC_ok : edgesOK vtx tab eC [22, 77, 484] 11 13 (13, 16, -5) (29, -22, 35) edgeC = true := by decide +kernel

/-- The supports that need no cell: views along the edges at the apex, normals of mirrors, and two views along an edge. -/
def free (T : Tri) (m : Msk) : Bool := zOK ed 0 1 T m || (edgeAt eA T m || edgeAt eB T m)

theorem tree_ok : treeOK (leafOK free eC (extra0 ++ extra1 ++ extra2) (cells0 ++ cells1 ++ cells2)) tree ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true := by decide +kernel

end ChippedRigid
