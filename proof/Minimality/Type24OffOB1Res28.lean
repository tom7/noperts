module
public import Minimality.Type24OffOB1Res26
public import Minimality.Type24OffOB1All28
public import Minimality.Type24OffOB1Spine2
/-!
# Type 24 off-`OB1`: the reduced dispatcher over `Q45ResWAll28` (job RES28 (12-01))
Re-bases `resW_dispatch_all26` on `Q45ResWAll28` and drops the two pieces `ResB2V`, `ResC2V`, which are
empty by `sp2_b2t_empty` / `sp2_c2t_empty` (with `Q45ResWAll12` from `Q45ResWAll26`).  The seven remaining
pieces are those of Res26 (B1T, C1T unchanged).
-/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- The reduced dispatcher without `ResB2V`, `ResC2V`. -/
def Q45ResSTG28 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResB1T x s ∨ ResJ0aF F s ∨ ResJ0bF F s ∨ ResK0K F s t ∨
    ResC1T x t ∨ ResJ0cF F t ∨ ResJ0dF F t

/-- The branch-tagged reduced residue (7 pieces). -/
def Q45ResWG28 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG28 F s t

/-- [PROVED] **Reduced dispatcher on the hole over `Q45ResWAll28`**: `ResB2V`, `ResC2V` are empty. -/
theorem resW_dispatch_all28 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG28 F := by
  have hR26 : Q45ResWAll26 F := all27_q45_to_all26 (all28_q45_to_all27 hR)
  have hR12 := all26_q45_to_all12 hR26
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  rcases resW_dispatch_all26 h hO hR26 with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · refine Or.inr ⟨s, t, hs, ht, hst, hd, ?_⟩
    rcases hp with h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (sp2_b2t_empty hR12 h.1 ht hd b1).elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact (sp2_c2t_empty hR12 h.1 hs hd b2).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

end Minimality.T24.OSpec
