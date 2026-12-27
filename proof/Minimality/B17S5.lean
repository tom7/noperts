module

public import Minimality.B17F5
public import Minimality.A11
public import Minimality.LCCell

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)

namespace Minimality.B17

variable {x : Fin 7 → ℝ³}

/-- lex-strict "vertex `v` below vertex `w`" at the view triple `(b, d, e)`. -/
def LL (x : Fin 7 → ℝ³) (b d e : ℝ³) (v w : Fin 7) : Prop :=
  LexLt3 (⟪x v, b⟫, ⟪x v, d⟫, ⟪x v, e⟫) (⟪x w, b⟫, ⟪x w, d⟫, ⟪x w, e⟫)

theorem ll_of_lt {b d e : ℝ³} {v w : Fin 7} (h : ⟪x v, b⟫ < ⟪x w, b⟫) : LL x b d e v w :=
  Or.inl (by simpa using h)

theorem ll_of_eq_lt {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ < ⟪x w, d⟫) :
    LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inl (by simpa using h1)⟩

theorem ll_of_le_tie {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ ≤ ⟪x w, b⟫) (h1 : ⟪x v, d⟫ < ⟪x w, d⟫) :
    LL x b d e v w := by
  rcases h0.lt_or_eq with h | h
  · exact ll_of_lt h
  · exact ll_of_eq_lt h h1

theorem lp_pos {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h
theorem lp_tie {a b c : ℝ} (h : a = 0) (h1 : 0 < b) : LexPos3 a b c := Or.inr ⟨h, Or.inl h1⟩
theorem lp_tie2 {a b c : ℝ} (h : a = 0) (h1 : b = 0) (h2 : 0 < c) : LexPos3 a b c :=
  Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩
theorem lp_neg {a b c : ℝ} (h : a < 0) : LexPos3 (-a) b c := Or.inl (neg_pos.2 h)

/-- The generic closer: a rim cycle with strict lex pairs. -/
theorem gen_closer (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (hk : 4 ≤ k)
    (hinj : Function.Injective c) (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S24 c U Dn) (b d e : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫)) (prs : List (ℕ × ℕ))
    (h : ∀ p ∈ prs, LL x b d e (c (p.1 : ℕ)) (c (p.2 : ℕ))) (hok : pairsRU k prs = true) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, b, d, e, hk, hinj, hcyc, hU, hD,
    robUniLex_of_pairs _ prs (fun p hp => h p hp) hok⟩

abbrev FU (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫
abbrev FD (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫)


/-! ## the sign-facts closer for `W` and `W0` -/

theorem fu_of {a b c : ℝ} (h : 0 ≤ a) (h1 : a = 0 → 0 < b) : LexPos3 a b c := by
  rcases h.lt_or_eq with h | h
  · exact lp_pos h
  · exact lp_tie h.symm (h1 h.symm)

theorem fd_of {a b c : ℝ} (h : a ≤ 0) (h1 : a = 0 → b < 0) : LexPos3 (-a) (-b) (-c) := by
  rcases h.lt_or_eq with h | h
  · exact lp_neg h
  · exact lp_tie (by rw [h]; simp) (neg_pos.2 (h1 h))

end Minimality.B17
