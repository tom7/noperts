module

public import Minimality.Type24OffOB1E26L
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `C` and `E` letters on `s = 1` / `TBs1` closed by one tilted e26 view (job OSPEC35)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2w.  On `s = 1` and the tie `TBs1` (`⟪x 2 - x 6, e5⟫ = 0`) the e26
level `x 2 - x 6` makes the face `0345` edge-on along `e5` (`x 3 - x 4 = t e5`, `x 5 - x 0 = e5`).  The e26 view breaks
these ties at level 3 by `x 0 - x 4`, which needs the acute angle at `0` (letter `E`).  The **P view**
`(x 2 - x 6, x 2 - x 3, -N3)` breaks them at level 2 instead: `⟪x 3 - x 4, x 2 - x 3⟫ = -t ⟪x 3 - x 6, e5⟫ < 0` and
`⟪x 5 - x 0, x 2 - x 3⟫ = -⟪x 3 - x 6, e5⟫ < 0` by the e26 side (letter `B`) alone.  `126` is up at level 2
(`-f126(x 3) > 0`), `236` is up at level 3 (`⟪N236, N3⟫ < 0`, `e26_dihedral` with `B` and `D`), `0345` up iff
`f3(x 6) < f3(x 2)`.  The rim `0 1 6 3 4` / `0 1 6 3 5` is `RobUniLex` with the two adjacent peaks `0, 1` when `6` is
below `1` (letter `C`) and with the peaks `1, 6` when `τ = ⟪x 0 - x 1, x 2 - x 6⟫ < 0`; `C` fails only where `τ < 0`
(`e26L_C`).  So **`B` and `D` alone give a lex cell** (`lexAny_of_e26P_s1`): letters `A`, `C`, `E` of `E26CondI` are
not needed, and of OSPEC31's residue `E26LFail` only the `D` clause is left, without its wall alternative
`a5 = 1 < a4` (empty on `s = 1` under the frame bracket `a4 c3 < a3 c4`, `e26M_a5_gt`): `E26MFail`, `e26MRes_of`.
`Q45ResWR10 = Q45ResWR7 ∧ E26MRes`, **`OpenSpecialR10`** (equivalent to `OpenSpecialR7`), chains `..._R10`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section E26M

/-- **`236` is up at level 3 of the P view** (`⟪N236, -N3⟫ > 0`) on `TBs1` from `D` and `B` (`e26_dihedral`,
`e26_orient`; as in `e26Cond_of_I`, without `A`, `C`, `E`). -/
theorem e26M_n7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hD : ⟪x 2 - x 6, x 4 - x 0⟫ < 0) : 0 < ⟪F.N 7, -F.N 3⟫ := by
  have hde5 : ⟪x 2 - x 6, x 5 - x 0⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; rw [inner_sub_left]; linarith
  obtain ⟨-, o3⟩ := e26_orient F hs hd
  have n7d : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub 7 2 6, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  have d7 := e26_dihedral F (F.N 7) 3 n7d
    (by rw [F.inner_sub 7 3 6, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring)
    (by rw [F.inner_sub 7 0 6, F.zero 7 6 (by decide)]; have := F.neg 7 0 (by decide); linarith) hde5
    (by rw [real_inner_comm (x 3 - x 6) (x 5 - x 0)]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hD hB) o3)
  rw [inner_neg_right, real_inner_comm]; linarith

open Minimality.T24.ViewGen in
/-- **The P view `(x 2 - x 6, x 2 - x 3, -N3)` is a lex cell on `s = 1`, `TBs1` from `B`, `D` and (`6` below `1` or
`τ < 0`)** (named lemma "E26P", OSPEC35).  Rim `0 1 6 3 4` (`0345` up) or `0 1 6 3 5` (down): `4 < 0` (`D`) and
`5 = 0` at level 1, `3 < 4` and `5 < 0` at level 2 (`B`), `3 < 5` at level 1; peaks `0, 1` (`6 < 1`) or `1, 6`
(`0 < 1`). -/
theorem lexAny_of_e26P (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hD : ⟪x 2 - x 6, x 4 - x 0⟫ < 0)
    (h16 : ⟪x 6 - x 1, x 2 - x 6⟫ < 0 ∨ ⟪x 0 - x 1, x 2 - x 6⟫ < 0) : Gen.LexAny F := by
  have n7 := e26M_n7 F (by rw [hs]; exact one_pos) hdec hT hB hD
  subst hs
  have hT' : ⟪x 5 - x 0, x 2 - x 6⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT
    rw [inner_sub_right, real_inner_comm, real_inner_comm (x 6)]; linarith
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, one_smul]; abel
  have hB' : ⟪x 5 - x 0, x 2 - x 3⟫ < 0 := by
    have e : ⟪x 5 - x 0, x 2 - x 3⟫ = ⟪x 5 - x 0, x 2 - x 6⟫ - ⟪x 3 - x 6, x 5 - x 0⟫ := by
      rw [real_inner_comm (x 5 - x 0) (x 3 - x 6), ← inner_sub_right]; congr 1; abel
    rw [e, hT']; linarith
  have l61 : ⟪x 6, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫ ∨ ⟪x 0, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫ := by
    rcases h16 with h | h
    · left; rw [inner_sub_left] at h; linarith
    · right; rw [inner_sub_left] at h; linarith
  have l40 : ⟪x 4, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by
    rw [real_inner_comm, inner_sub_left] at hD; linarith
  have l34 : ⟪x 3, x 2 - x 6⟫ = ⟪x 4, x 2 - x 6⟫ := by
    have : ⟪x 3 - x 4, x 2 - x 6⟫ = 0 := by rw [h34, inner_smul_left, hT']; simp
    rw [inner_sub_left] at this; linarith
  have l50 : ⟪x 5, x 2 - x 6⟫ = ⟪x 0, x 2 - x 6⟫ := by rw [inner_sub_left] at hT'; linarith
  have l35 : ⟪x 3, x 2 - x 6⟫ < ⟪x 5, x 2 - x 6⟫ := by linarith
  have m34 : ⟪x 3, x 2 - x 3⟫ < ⟪x 4, x 2 - x 3⟫ := by
    have : ⟪x 3 - x 4, x 2 - x 3⟫ = t * ⟪x 5 - x 0, x 2 - x 3⟫ := by rw [h34, real_inner_smul_left]
    rw [inner_sub_left] at this; nlinarith
  have m50 : ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by rw [inner_sub_left] at hB'; linarith
  rcases lt_trichotomy ⟪F.N 3, x 2 - x 6⟫ 0 with h3 | h3 | h3
  · exact lexAny_of_view F ![.pair 2 6, .pair 2 3, .nrm 3 false] ![0, 0, 0] rimEB UEB DnEB
      [(3, 0, .neg), (7, 2, .pos)] ⟨h3, n7⟩
      [[(6, 1, 0, .neg), (0, 1, 0, .neg)], [(3, 5, 0, .neg)], [(5, 0, 0, .zero)], [(5, 0, 1, .neg)]]
      ⟨l61, l35, l50, m50⟩ [] trivial [] trivial (by decide)
  · exact lexAny_of_view F ![.pair 2 6, .pair 2 3, .nrm 3 false] ![0, 0, 0] rimEB UEB DnEB
      [(3, 0, .zero), (7, 2, .pos)] ⟨h3, n7⟩
      [[(6, 1, 0, .neg), (0, 1, 0, .neg)], [(3, 5, 0, .neg)], [(5, 0, 0, .zero)], [(5, 0, 1, .neg)]]
      ⟨l61, l35, l50, m50⟩ [] trivial [] trivial (by decide)
  · exact lexAny_of_view F ![.pair 2 6, .pair 2 3, .nrm 3 false] ![0, 0, 0] rimEA UEA DnEA
      [(3, 0, .pos), (7, 2, .pos)] ⟨h3, n7⟩
      [[(6, 1, 0, .neg), (0, 1, 0, .neg)], [(3, 4, 0, .zero)], [(3, 4, 1, .neg)], [(4, 0, 0, .neg)]]
      ⟨l61, l34, m34, l40⟩ [] trivial [] trivial (by decide)

/-- **Negative control**: without `6 < 1` and `0 < 1` (only the chain `3 < 4 < 0`) the P view check fails. -/
example : ViewGen.viewOK ![.pair 2 6, .pair 2 3, .nrm 3 false] rimEA UEA DnEA
    [(3, 0, .pos), (7, 2, .pos)] [[(3, 4, 0, .zero)], [(3, 4, 1, .neg)], [(4, 0, 0, .neg)]] [] [] = false := by
  decide

/-- **`B` and `D` give a lex cell on `s = 1` / `TBs1`** (`a5 ≥ 1`): `6` below `1`, or else `τ < 0` (`e26L_C`). -/
theorem lexAny_of_e26P_s1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h5 : 1 ≤ oblX0 x 5) (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hD : ⟪x 2 - x 6, x 4 - x 0⟫ < 0) : Gen.LexAny F := by
  refine lexAny_of_e26P F hs ht0 hdec hT hB hD ?_
  by_cases hC : ⟪x 6 - x 1, x 2 - x 6⟫ < 0
  · exact Or.inl hC
  · push Not at hC
    have hX : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 := by
      rw [← neg_sub (x 6) (x 1), inner_neg_left]; linarith
    exact Or.inr (e26L_C F h5 hT hX).1

/-! ### The residue: only the `D` clause of `E26LFail`, without the wall -/

/-- **No wall `a5 = 1` on `s = 1` in the open region**: `a4 c3 - a3 c4 = t (a4 c5 - (a5 - 1) c4)` (`e26L_coords`),
so the frame bracket `a4 c3 - a3 c4 < 0` forces `a5 > 1`. -/
theorem e26M_a5_gt (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht0 : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0))
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : 1 < oblX0 x 5 := by
  have T := M4.type24OfFac F
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  obtain ⟨ha, -, hc⟩ := e26L_coords F hdec
  have e : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 =
      t * (oblX0 x 4 * oblX6 x 5 - (oblX0 x 5 - 1) * oblX6 x 4) := by
    have ha' : oblX0 x 3 = oblX0 x 4 + t * (oblX0 x 5 - 1) := by linarith
    rw [ha', hc]; ring
  by_contra h; push Not at h
  have : 0 < oblX0 x 4 * oblX6 x 5 - (oblX0 x 5 - 1) * oblX6 x 4 := by
    nlinarith [mul_pos ha4 hc5, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - oblX0 x 5) hc4.le]
  nlinarith [mul_pos ht0 this]

/-- The `D` failure on the e26 side (`E26LFail`'s middle clause, the wall `a5 = 1 < a4` removed by `e26M_a5_gt`):
`2` not below `6` along `e4`, `τ Z < 0`, and `D = 0` or the obtuse angle at `0`. -/
def E26MFail (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫ ∧ ⟪x 0 - x 1, x 2 - x 6⟫ * e26LZ x < 0 ∧
    (⟪x 2 - x 6, x 4 - x 0⟫ = 0 ∨ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0)

/-- **Off the P view and the mirror Bs view, on `s = 1` / `TBs1` / the e26 side, the `D` letter fails explicitly**
(no `h6hi` needed). -/
theorem e26M_letters (F : S0xFac 9 s0x_S24 x) {t : ℝ}
    (hb1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hbc : 0 < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : 0 < ⟪x 3 - x 6, x 5 - x 0⟫) (hL : ¬ Gen.LexAny F)
    (hM : 0 < ⟪x 2 - x 6, x 4 - x 0⟫ → 0 < ⟪x 4 - x 0, x 5 - x 0⟫ →
      (1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) → False) :
    E26MFail x := by
  have h5 := e26M_a5_gt F ht0 hdec hb1
  by_cases hD : ⟪x 2 - x 6, x 4 - x 0⟫ < 0
  · exact (hL (lexAny_of_e26P_s1 F h5.le rfl ht0 hdec hT hB hD)).elim
  push Not at hD
  refine ⟨hD, e26L_D F hbc hT hD, ?_⟩
  rcases hD.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  by_contra hE; push Not at hE
  exact hM h0 hE.2 (Or.inl h5)

/-- The `s = 1` side: on `TBs1` and the e26 side, the `D` failure (`h6hi` dropped: the P view does not use it). -/
def E26MRes1 (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26MFail x

/-- Both sides: `s = 1` and its mirror `t = 1` (`x ∘ pi24`). -/
def E26MRes (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  E26MRes1 x s ∧ E26MRes1 (x ∘ Sym.pi24) t

/-- **Off every lex cell, on the `Q45ResSTS` branch, only the `D` failures are left** (`e26M_letters` for `F` and
`Sym.sym24 F`; the mirror Bs views exclude the acute `D` failure as in `e26LRes_of`). -/
theorem e26MRes_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTS F s t) (hL : ¬ Gen.LexAny F) :
    E26MRes x s t := by
  have hbc := e26L_bc_pos F b3 b4
  constructor
  · intro hs hT hB
    subst hs
    exact e26M_letters F b1 hbc ht0 hdec hT hB hL
      (fun hD hE ha => h.1.1.2.2.1 (bsCondSym_of_s1D F rfl ht0 hdec hT hB hD hE ha))
  · intro ht hT hB
    subst ht
    have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
        (1 : ℝ) • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
      simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
      rw [hdec]; abel
    have hL' : ¬ Gen.LexAny (Sym.sym24 F) := fun hc => hL (Sym.lexAny_sym F hc)
    have b1' : oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 3 - oblX0 (x ∘ Sym.pi24) 3 * oblX6 (x ∘ Sym.pi24) 4 < 0 := by
      rw [Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]
      linarith
    have hbc' : 0 < oblX2 (x ∘ Sym.pi24) 5 * oblX6 (x ∘ Sym.pi24) 4 -
        oblX2 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 5 := by
      rw [Sym.oblX2_comp_pi24, Sym.oblX2_comp_pi24, Sym.oblX6_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_4, Sym.pi24_5]
      linarith
    refine e26M_letters (Sym.sym24 F) b1' hbc' hs0 hdec' hT hB hL' (fun hD hE ha => h.1.1.2.1 ?_)
    unfold Q45TieLocusBs1 at hT
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
      at hT hB hD hE
    rw [Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.pi24_4, Sym.pi24_5] at ha
    have hT' : Q45TieLocusCt1 x := hT.symm
    have hE' : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by rw [real_inner_comm]; exact hE
    exact bsCond_of_t1D F hs0 rfl hdec hT' hB hD hE' ha

/-- `Q45ResWR7` with the `C` / `E` failures removed (`E26MRes` at its decomposition). -/
def Q45ResWR10 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR7 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26MRes x s t

/-- **`Q45ResWR7` off every lex cell is in `Q45ResWR10`** under the frame signs. -/
theorem q45ResWR10_of_R7 {F : S0xFac 9 s0x_S24 x}
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (h : Q45ResWR7 F) (hL : ¬ Gen.LexAny F) :
    Q45ResWR10 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hP⟩ := h.1.1.1.1.1.1.1
  exact ⟨s, t, hs, ht, hst, hd, e26MRes_of F hs ht b1 b2 b3 b4 hd hP.1.1.1.1 hL⟩

/-- [OPEN] **The special piece with only the `D` failures left on `s = 1` / `t = 1` (OSPEC35), Rupert form**:
`OpenSpecialR7` with `Q45ResWR10` in place of `Q45ResWR7` (equivalent: `openSpecialR10_iff_R7`). -/
def OpenSpecialR10 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR10 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR10 ↔ OpenSpecialR7` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR10_iff_R7 : OpenSpecialR10 ↔ OpenSpecialR7 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR10_of_R7 b1 b2 b3 b4 hr hL) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (OSPEC35: only the `D` letters left) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R10 (h1 : OpenOB1) (h2 : OpenSpecialR10) : Open24Rupert :=
  open24Rupert_of_split_R7 h1 (openSpecialR10_iff_R7.1 h2)

end E26M

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR10` (OSPEC35). -/
theorem open24Rupert_of_cellCoverEmpty28_R10 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR10) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R7 hN (OSpec.openSpecialR10_iff_R7.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR10`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R10 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR10) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R7 hN (OSpec.openSpecialR10_iff_R7.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR10`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R10 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR10) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R7 hN (OSpec.openSpecialR10_iff_R7.1 hS)

end Minimality.T24.Cell
