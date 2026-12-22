module

public import Minimality.MirrorSym

@[expose] public section

/-!
# G13Mix: the two small G13 corner Props reduced to explicit level-chord letters

`G13MixL_open9` and `G13TieTie_open9_L` conclude `False` from `G13Hyp` (which contains `¬ IsRupert`).
So each is implied by a single Rupert closer.  Here the closer is stated as a plain `LCRows` letter
at `x` or at the mirror, and the two Props are derived from the letter Props.  The letter Props are
the only open content.  Sampled (exact BigRat, see REPORT.md): every sampled point of both corners
satisfies `LCRows F 6 3 5 2` or `LCRows (sym24 F) 6 3 5 2`, i.e. f6 a3 b5 c2 at `x` or at the mirror.
-/

namespace Minimality.G13Mix

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5 Minimality.ChainTails6
  Minimality.ChainTails7 Minimality.ChainTails8 Minimality.ChainTails9 Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner3Proof Minimality.G13Corner7Proof
  Minimality.G13Corner8Proof Minimality.G13Corner9Proof Minimality.MirrorSym Minimality.T24.Kenobi

variable {x : Fin 7 → ℝ³}

/-- Closer for the hypotheses of the mixed corner: a level-chord letter at `x` or at the mirror. -/
def LetterEither {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (f : Fin 9) (a b c : Fin 7) : Prop :=
  LCRows F f a b c ∨ LCRows (sym24 F) f a b c

theorem rupert_of_letterEither (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b c : Fin 7}
    (ha : a ∈ s0x_S24 f) (hb : b ∈ s0x_S24 f) (hc : c ∈ s0x_S24 f)
    (h : LetterEither F f a b c) : IsRupert (univ.image x) := by
  rcases h with h | h
  · exact isRupert_of_LCRows F ha hb hc h
  · exact isRupert_of_comp_pi24 (isRupert_of_LCRows (sym24 F) ha hb hc h)

end Minimality.G13Mix
