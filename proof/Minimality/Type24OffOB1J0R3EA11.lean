module

public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1J0AsmIV

/-!
# Type24OffOB1J0R3EA11

J0 regime III at s = t = 1 (the D1 / D2 rays of the slab): letter j0r3_EA11, the view E_A = (x0 - x4, x6 - x4, x3 - x4) of a131_EA with facet 6 decided at the second level (<N6, x0 - x4> = 0 since x5 - x3 = x0 - x4; <N6, x6 - x4> < 0 from gamma > 0 and 1 < beta).  Closes every in-piece face at s = t = 1 (24966 of 24966 sampled; RISK-OFFOB1-1201 J0 REGIMES I III IV: RAY AND CONE CLOSERS).  h5 of a131_EA dropped (unused).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

local macro "ips " I:term : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I])

/-- clause at s = t = 1 -/
theorem j0r3_ea11_cl (F : S0xFac 9 s0x_S24 x) (I : JIp x 1 1) (hB : 0 < vmB x) :
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) ∨
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
  left
  rw [ea_lt]; ips I
  right
  refine ⟨by ring, Or.inr ⟨by ring, ?_⟩⟩
  norm_num
  exact hB

/-- facet 6 at level 1 (second level) -/
theorem j0r3_ea11_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : s = 1) (ht : t = 1) (hga : 0 < vmGa x) (hbe : 1 < vmBe x) :
    LexPos3 (-⟪F.N 6, x 0 - x 4⟫) (-⟪F.N 6, x 6 - x 4⟫) (-⟪F.N 6, x 3 - x 4⟫) := by
  have e : F.f 6 (x 2) - F.f 6 (x 4) = vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) +
      vmBe x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) := vm_expand F hc hRA hd 6 2
  have e6 := j0la_n6 F hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e
  subst hs ht
  have n0 : ⟪F.N 6, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub]; linarith
  have h0 : F.f 6 (x 0) - F.f 6 (x 4) = 0 := by rw [F.inner_sub] at n0; exact n0
  have n1 : ⟪F.N 6, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub]
    rw [h0] at e
    by_contra hn
    nlinarith [mul_nonneg hga.le (not_lt.1 hn), mul_pos (sub_pos.2 hbe) (neg_pos.2 f4)]
  rw [n0]
  exact Or.inr ⟨by simp, Or.inl (by linarith)⟩

theorem j0r3_EA11 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : s = 1) (ht : t = 1)
    (h4 : 1 ≤ oblX0 x 4) (hbe : 1 < vmBe x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have hga := vm_gamma_pos F hc hRA' hd
  have f6 := j0r3_ea11_f6 F hc hRA' hd hs ht hga hbe
  have ht0 : 0 < t := by rw [ht]; norm_num
  have hm : 0 < s + t - 1 := by rw [hs, ht]; norm_num
  have I := j0la_ip F hc hRA' hd ht0
  have hf5 := ea_f5lex F h4
  obtain ⟨l60, l62, l36, l32, l35⟩ := ea_lex F I hA hB hC hal ht0 hm
  have cl : LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) ∨
    LexLt3 (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F eaL (![0, 0, 0] : Fin 3 → ℝ³) 5) := by
    subst hs ht
    exact j0r3_ea11_cl F I hB
  by_cases h7 : 1 < vmBe x + vmGa x
  · exact lexAny_of_view F eaL (![0, 0, 0] : Fin 3 → ℝ³) eaRim4
      ({0, 1, 2, 5} : Finset (Fin 9)) ({3, 4, 6, 7, 8} : Finset (Fin 9))
      [(7, 0, SignType.neg)] (ea_f7neg F hc hRA' hd hal h7) [] trivial
      [(5, true), (6, false)] ⟨hf5, f6⟩ [[(6, 0)], [(6, 2)], [(0, 5), (2, 5)]] ⟨l60, l62, cl⟩ (by decide)
  · exact lexAny_of_view F eaL (![0, 0, 0] : Fin 3 → ℝ³) eaRim5
      ({0, 1, 2, 5, 7} : Finset (Fin 9)) ({3, 4, 6, 8} : Finset (Fin 9))
      [] trivial [] trivial
      [(5, true), (6, false), (7, true)] ⟨hf5, f6, ea_f7lex F hc hRA' hd hal (not_lt.1 h7)⟩
      [[(3, 6)], [(6, 0)], [(3, 2)], [(0, 5), (2, 5)]] ⟨l36, l60, l32, cl⟩ (by decide)

end Minimality.T24.OSpec
