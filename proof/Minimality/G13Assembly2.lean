module

public import MathlibSubset
public import Minimality.G13Generic
public import Minimality.OffBandWlog

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the mirror image of a solid in `CoreRestDomain` is in it (`coreRest_mirror`)
-/

namespace Minimality.G13Assembly2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close Minimality.FootView012 Minimality.FootView012b
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.Z0 Minimality.T24.ChamberAssembly Minimality.FootView126
  Minimality.FootView025 Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails13 Minimality.G13Generic

variable {x : Fin 7 → ℝ³}

/-- The box `b1` of `g13_generic`: `0 < N4.V012`, `N7.V012 < 0`.  `b2` is `G13b1` of the mirror. -/
def G13b1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, V012 x⟫ ∧ ⟪F.N 7, V012 x⟫ < 0

/-- The two generic Props at one point (`G13N8b1` is now a theorem, `g13N8b1_of_core`). -/
def G13Props (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  G13WeakNoAlt x ∧ G13NoTwoMax5Hyp x F

/-- Facet data with the same values and normals are equal. -/
theorem s0xFac_ext {y : Fin 7 → ℝ³} (A B : S0xFac 9 s0x_S24 y) (h1 : A.f = B.f) (h2 : A.N = B.N) :
    A = B := by
  cases A; cases B; simp_all

/-- The mirror of a `CoreRestDomain` point, at `sym24 F`, unless there is an inward motion. -/
theorem coreRest_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CoreRestDomain x F s t)
    (hR : ¬ HasInwardMotion (univ.image x)) : CoreRestDomain (x ∘ pi24) (sym24 F) t s := by
  rcases Minimality.OffBandWlog.mirror_dom' h with h' | ⟨G, hGf, hG⟩
  · exact absurd h' hR
  have hf : G.f = (sym24 F).f := funext fun t => funext (hGf t)
  have hN : G.N = (sym24 F).N := by
    funext t
    apply ext_inner_left ℝ
    intro v
    have h1 := G.hN t v 0
    have h2 := (sym24 F).hN t v 0
    rw [hf] at h1
    simp only [sub_zero] at h1 h2
    rw [real_inner_comm, ← h1, real_inner_comm, ← h2]
  have := s0xFac_ext G (sym24 F) hf hN
  subst this
  exact hG

end Minimality.G13Assembly2
