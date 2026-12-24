module

public import MinimalityExtra.ClassicFits

/-!
# The Noperts near Septopert Classic, given three facts about Septopert Classic

`nopertsNearSeptopertClassic_of_tables`: near Septopert Classic, the Noperts are exactly the solids with its symmetry. The three hypotheses are those of
`ClassicNear.fits_trivial`: the far tables and the certificate of the mirror cap, which are checked by compiled programs, and the near part `NearHolds`.
That Septopert Classic is rigid to first order (`ClassicRigid.hrig_classic`) is proved in full.
-/

@[expose] public section

namespace MinimalityExtra

open SeptopertClassic SeptopertClassic.SolutionTree ThreefoldNear

theorem nopertsNearSeptopertClassic_of_tables (hF : FarTablesValid) (hN : ClassicNear.NearHolds) (hC : CapFitHolds) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - classic i‖ < ε) →
      (¬ IsRupert (Finset.univ.image w) ↔
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) :=
  nopertsNearSeptopertClassic_of_fits (ClassicNear.fits_trivial hF hN hC)

end MinimalityExtra
