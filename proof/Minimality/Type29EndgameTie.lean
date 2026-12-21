module

public import Minimality.Type29Transport

/-!
# Type 29: the Transport endgame on the tie `t c = s e` (Astra A206 sections 1-2)

`endgame_tie`: the hypotheses of `Transport.endgame` with its guard `hii` replaced by
`t c = s e ∧ 0 < F0` give a contradiction (a first-order free view near the equal-depth
view of x1, x2, x3, x6).  `endgame'` combines it with `Transport.endgame`, and `dq_nonneg`
is the unguarded exchange row `DQ ≥ 0` (A206 (12)).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.EndgameTie
open Minimality.H29.Edge34 Minimality.H29.Transport

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- A206 sections 1-2 (OPEN in Lean: Hydrogen HT515). -/
theorem endgame_tie (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h23 : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (htie : t * c = s * e)
    (hF0 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) : False := by
  sorry

/-- `Transport.endgame` without the disequality `t c ≠ s e` in its second guard. -/
theorem endgame' (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h23 : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (hii : (0 ≤ s * k - (1 - t) * c - s * e ∧ 0 ≤ t * (c - k) - (s - 1) * e ∧
        0 < (s * k - (1 - t) * c - s * e) + (t * (c - k) - (s - 1) * e)) ∨
      0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) : False := by
  rcases hii with h1 | hF0
  · exact endgame N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 (Or.inl h1)
  · by_cases htie : t * c = s * e
    · exact endgame_tie N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 htie hF0
    · exact endgame N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 (Or.inr ⟨htie, hF0⟩)

/-- A206 (12): the exchange row `DQ ≥ 0` with no tie guard. -/
theorem dq_nonneg (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hF0 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) :
    0 ≤ ⟪x 2 - x 3, QQ x h k⟫ :=
  le_of_not_gt fun h23 => endgame' N hN hOB ha2 hb0 L H hNn ht1 hg hhk hL h23 (Or.inr hF0)

end Minimality.H29.EndgameTie
