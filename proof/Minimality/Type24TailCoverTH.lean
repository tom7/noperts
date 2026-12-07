/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailEmpty
public import Minimality.Type24TailS319
public import Minimality.Type24TailS0S60

@[expose] public section

/-!
# Type 24 tail cover assembly on `T ∧ H` (`Type24TailCoverTH`)

Assembles `tail_cover'` with HT91–HT98 (`TailEmpty`, `TailHinge`, `TailS319`, `TailS0S60`)
to prove `tail_cover_of_TH : IsRupert (univ.image x)` across all 16 note-order choices
`(i, j) : Fin 4 × Fin 4` on `T ∧ H`, modulo:
- the open witness/SAMP conditions `S0Open`, `S60Open`, `S319Open`,
- the `dd ≥ 1` tie-stratum fallback `htie` (one unified hypothesis).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TailCoverTH

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TailEmpty
  Minimality.T24.TailS319 Minimality.T24.TailS410 Minimality.T24.TailS0S60

/-- **Full 16-choice assembly `tail_cover_of_TH` on `T ∧ H`:**
combines `tail_cover'` (`HT94`), `tailCert_22` (`HT93`), `tailCert_240_of_TH` /
`tailCert_418_of_TH` (`HT96`), `tailCert_j3_of_T` / `tailCert_12_of_T` (`HT97`),
and `tailCert_00_of_TH`, `tailCert_02_of_TH`, `tailCert_10_of_TH`, `tailCert_20_of_TH` (`HT98`). -/
theorem tail_cover_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (q0_3 s0_3 q0_412 s0_412 : Fin 3 → ℝ)
    (hS0 : S0Open (frameY x 1 0 2 6) q0_3 s0_3 q0_412 s0_412)
    (q0_70 s0_70 q0_92 s0_92 : Fin 3 → ℝ)
    (hS60 : S60Open (frameY x 1 0 2 6) q0_70 s0_70 q0_92 s0_92)
    (q0_319 s0_319 : Fin 3 → ℝ)
    (hS319 : S319Open (frameY x 1 0 2 6) q0_319 s0_319)
    (htie : (∃ i : Fin 4, pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i 0) = 0) ∨
      (∃ j : Fin 4, pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j 0) = 0) →
      IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  refine tail_cover' F hC hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 hg36 hGo ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact tailCert_00_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      q0_3 s0_3 q0_412 s0_412 hS0 (fun h => htie (Or.inl ⟨0, h⟩))
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨1, h⟩)) 0
  · exact tailCert_02_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      q0_3 s0_3 q0_412 s0_412 hS0 (fun h => htie (Or.inl ⟨0, h⟩))
  · exact tailCert_j3_of_T F hC hg5 0
  · exact tailCert_10_of_TH F hC hs ht hx3 hg1 q0_319 s0_319 hS319
      (fun h => htie (Or.inl ⟨1, h⟩))
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨1, h⟩)) 1
  · exact tailCert_12_of_T F hC hs ht hx3 hg1 hg5 hg6
  · exact tailCert_j3_of_T F hC hg5 1
  · exact tailCert_20_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      q0_70 s0_70 q0_92 s0_92 hS60 (fun h => htie (Or.inr ⟨0, h⟩))
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨1, h⟩)) 2
  · exact absurd rfl hij
  · exact tailCert_j3_of_T F hC hg5 2
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 0
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 1
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 2
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 3

/-- **Open-witness-free 16-choice assembly `tail_cover_of_TH'` on `T ∧ H`:**
eliminates `q0_*`, `s0_*`, `hS0`, `hS60`, `hS319` using `tailCert_00_of_TH'`,
`tailCert_02_of_TH'`, `tailCert_10_of_TH'`, `tailCert_20_of_TH'`, leaving only
`hsamp319`, `hg1t` (the codimension-2 `g1 = 0 ∧ t = 1` exclusion), and `htie`. -/
theorem tail_cover_of_TH' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6)) (hg6 : F.f 8 (x 2) ≤ F.f 8 (x 5))
    (hg13 : F.f 4 (x 3) < F.f 4 (x 2) ∨ F.f 6 (x 6) < F.f 6 (x 4))
    (hg56 : F.f 2 (x 3) < F.f 2 (x 6) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hg36 : F.f 6 (x 6) < F.f 6 (x 4) ∨ F.f 8 (x 2) < F.f 8 (x 5))
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hsamp319 : S319Samp (frameY x 1 0 2 6))
    (hg1t : 0 < -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ∨ 1 < t)
    (htie : (∃ i : Fin 4, pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 i 0) = 0) ∨
      (∃ j : Fin 4, pairG (frameGram x 1 0 2 6) (rowL2_note x 1 0 2 6 j 0) = 0) →
      IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  refine tail_cover' F hC hs ht hx3 hg1 hg3 hg5 hg6 hg13 hg56 hg36 hGo ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact tailCert_00_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨0, h⟩))
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨1, h⟩)) 0
  · exact tailCert_02_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨0, h⟩))
  · exact tailCert_j3_of_T F hC hg5 0
  · exact tailCert_10_of_TH' F hC hs ht hx3 hg1 hPhiB hsamp319 hg1t
      (fun h => htie (Or.inl ⟨1, h⟩))
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨1, h⟩)) 1
  · exact tailCert_12_of_T F hC hs ht hx3 hg1 hg5 hg6
  · exact tailCert_j3_of_T F hC hg5 1
  · exact tailCert_20_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hg6 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨0, h⟩))
  · exact tailCert_240_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inr ⟨1, h⟩)) 2
  · exact absurd rfl hij
  · exact tailCert_j3_of_T F hC hg5 2
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 0
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 1
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 2
  · exact tailCert_418_of_TH F hC hs ht hx3 hg1 hg5 hPhiA hPhiB
      (fun h => htie (Or.inl ⟨3, h⟩)) 3

end Minimality.T24.TailCoverTH