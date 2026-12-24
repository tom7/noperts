module

public import Minimality.Type29.SlabH0

/-!
# Type 29: the slab `h2 ≤ h0`

Vertex 5 is strictly below facet 012: `a0 h2 < a2 h0`.  With `h2 ≤ h0 ≤ 1` this forces `0 < g5`, except when
`h0 = h2 = 1`.  Cell W closes `s < 1`, so what is left has `1 ≤ s`; for `1 < s` the edge cell E15a2 is live.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H29 Minimality.H29.StageG Minimality.EdgeTie

namespace Minimality.SlabH2

variable {x : Fin 7 → ℝ³}

theorem g5_pos_of_h2_le_h0 (N : NF29 x) (ha2 : N.a2 < 0) (h0 : N.h0 ≤ 1) (h : N.h2 ≤ N.h0) :
    0 < g5 N ∨ (N.h0 = 1 ∧ N.h2 = 1) := by
  have hQ := N.hF5
  have h2 := N.hh2
  have hac : N.a0 < N.a2 := by
    nlinarith [mul_nonneg (neg_pos.2 ha2).le (sub_nonneg.2 h), N.hh0]
  rcases lt_or_eq_of_le (h.trans h0) with hk | hk
  · left
    unfold g5
    nlinarith [mul_pos (sub_pos.2 hac) (sub_pos.2 hk), mul_nonneg (neg_pos.2 ha2).le (sub_nonneg.2 h)]
  · exact Or.inr ⟨le_antisymm h0 (hk ▸ h), hk⟩

theorem slab_h2 (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N) (h : N.h2 ≤ N.h0) :
    (0 < g5 N ∧ 1 ≤ N.s) ∨ (N.h0 = 1 ∧ N.h2 = 1) := by
  have h0 := Minimality.SlabH0.h0_le_one N hN hD
  refine (g5_pos_of_h2_le_h0 N hD.ha2 h0 h).imp_left fun hg => ⟨hg, ?_⟩
  by_contra hs
  exact cellW_closed N hD.hOB (fun hl => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj hl)) hD.hb0 hg
    (by linarith [hD.ha2, h.trans h0]) (not_le.1 hs)

end Minimality.SlabH2
