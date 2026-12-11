module

public import Minimality.Type24TailFinal
public import Minimality.Type24TMH3B

@[expose] public section

/-!
# The type-24 tail region `T` is Rupert

`T` = chamber (`S0xFac 9 s0x_S24`, `CbarIn`, Lemma M frame with `s, t > 0`) together with
`g1, g3, g5, g6 ≥ 0` and the strictness disjunctions `hg13`, `hg56`, `hg36`, under OB1.
Split on the hinge `H = {Φ_A ≥ 0, Φ_B ≥ 0}`:
* on `H`: `tail_cover_of_TH_final` (Type24TailFinal, Carbon A171 / A174 squares, Hydrogen ties);
* off `H`: `tmh_cover` (Type24TMH3 / TMH3B, the square family K_sq and its π₂₄ mirror).
-/

namespace Minimality.T24.TailRegion

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.TailHinge Minimality.T24.TailCerts Minimality.T24.Sym

theorem tail_region_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) :
    IsRupert (univ.image x) := by
  by_cases hA : 0 ≤ PhiA (frameY x 1 0 2 6)
  · by_cases hB : 0 ≤ PhiB (frameY x 1 0 2 6)
    · exact TailFinal.tail_cover_of_TH_final F hC hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 hg36 hGo hA hB
    · exact TMH3.tmh_cover F hC hGo hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 (Or.inr (not_le.mp hB))
  · exact TMH3.tmh_cover F hC hGo hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 (Or.inl (not_le.mp hA))

end Minimality.T24.TailRegion
