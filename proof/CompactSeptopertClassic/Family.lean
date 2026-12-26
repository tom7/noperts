module

public import CompactSeptopertClassic.Final
public import Compact.UniqueFrame
public import MinimalityExtra.NearSeptopertClassic
import MinimalityExtra.SeptopertClassicRigid

@[expose] public section

/-!
# The solids near Septopert Classic

As in `CompactSeptopert/Family.lean`: the certificates exclude also the fits with contact, and so the theorem about the solids near Septopert Classic needs no tables.
-/

namespace CompactSeptopertClassic

open Compact MinimalityExtra ThreefoldNear

/-- **Septopert Classic fits into itself only by its symmetries**, also with contact. -/
theorem fitsBySymmetry : FitsBySymmetry septopertClassic.vert Symmetry.perms :=
  fitsBySymmetry_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsE.regionOK, testsG.regionOK, testsW0.regionOK, testsW1.regionOK⟩ check_0 check_1 check_2 check_3

/-- The three edges at the apex. -/
def edges : Fin 3 → Fin 3 → ℤ := ![![-426431, 841858, 841858], ![841858, -426431, 841858], ![841858, 841858, -426431]]

theorem edges_perm : ∀ g ∈ Symmetry.perms, ∃ π : Equiv.Perm (Fin 3), ∀ k, g.mulVec (edges k) = edges (π k) := by decide +kernel

/-- The same in the terms of `ThreefoldNear`: the shadows of the three edges at the apex are the same, up to a permutation. -/
theorem fits_trivial : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
    (∀ i, o + Robust.sh Ri (classic i) ∈ convexHull ℝ (Set.range fun j => Robust.sh Ro (classic j))) →
    ∃ π : Equiv.Perm (Fin 3), ∀ i, Robust.sh Ri (classic (up i) - classic 6) = Robust.sh Ro (classic (up (π i)) - classic 6) :=
  fitsBySymmetry.permutes (one_mem _) (a := 0) (s := 1) (σ := (id : Fin 7 → Fin 7)) Function.surjective_id
    (fun i => by ext k; fin_cases i <;> fin_cases k <;> simp [septopertClassic, Solid.vert, vec, classic])
    edges_perm (q := fun k => classic (up k) - classic 6) one_ne_zero fun k => by ext i; fin_cases k <;> fin_cases i <;> simp [edges, classic, up] <;> norm_num

/-- **The noperts near Septopert Classic are exactly the solids with its symmetry.** -/
theorem nopertsNearSeptopertClassic : NopertsNearSeptopertClassic :=
  nopertsNearSeptopertClassic_of_fits fits_trivial

end CompactSeptopertClassic

end

/--
info: 'CompactSeptopertClassic.nopertsNearSeptopertClassic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertClassic.nopertsNearSeptopertClassic
