module

public import Minimality.A42ge
public import Minimality.GenericCovector
public import Minimality.GenericOrthoFrame
public import Minimality.PgAsm
public import Minimality.PgTie
public import Minimality.G11bN3Close
public import Minimality.SwOpen
public import Minimality.FEndPg
public import Minimality.A48
public import Minimality.A43

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split
open Minimality.T24.SAT Minimality.A41f
open Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j
open Minimality.A42ge Minimality.PgAsm Minimality.A42lt

namespace Minimality.A48b

variable {x : Fin 7 → ℝ³}

private theorem s24_sep :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

/-- `CoreRestDomain` (its `¬ FreeAny`) excludes `SplitAny`. -/
theorem noSplit_of_dom (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ¬ Gen.SplitAny F :=
  fun h => hCR.2.2.2.1 (Gen.freeAny_of_splitAny F (EdgeViewLink.inj_of_fac24 F) s24_sep h)

/-- `pg2a` with its `Orth235` conclusion exposed (copy of `PgAsm.pg2a`, last line kept). -/
theorem pg2a_orth (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (h : H38Res4 x F s t)
    (hp1 : Yf x 3 0 = 1) (hd1 : Yf x 5 0 = 1) : Orth235 x F := by
  have hF := h.1
  have hO := h.2.1
  have hCR := h38_dom hF
  have hQ : HighQ1 x F t := by
    rcases high38_reduce_h38 hF hO with h1 | h1 | h1
    · exact absurd h1.2.2.1 (by rw [hp1, hd1]; exact lt_irrefl _)
    · exact absurd h1.2.2.1 (by rw [hp1, hd1]; exact lt_irrefl _)
    · exact h1
  have ht1 : 1 ≤ t := t1_highQ1 hQ (by rw [hp1, hd1])
  obtain ⟨hq1, he1, -, -, -, -, -, -, hd11, -⟩ := hQ
  obtain ⟨hi0, hj0, -⟩ := hd11 hd1
  have hs : 0 < s := h38_hs hF
  obtain ⟨c0, c1, c2⟩ := A38.coords_comb' F hCR
  obtain ⟨hb4, hc4, hcc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd5, he5, hf5⟩ := yf_pos' F 5 (by decide)
  have hA : Yf x 4 0 = 1 := by
    rw [hp1, hd1] at c0
    have : s * (Yf x 4 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hs.ne'
    · linarith
  have hq : Yf x 5 1 < Yf x 3 1 := by rw [hq1]; exact he1
  have hr : Yf x 5 2 ≤ Yf x 3 2 := by
    nlinarith [mul_pos hs hcc, mul_nonneg (sub_nonneg.2 ht1) hf5.le]
  have hJ := jge_pd F hF (by rw [hp1, hd1]) hq hr
  have hD4 := d4_gt_one F hF hO hJ
  have hdet := (coords_h38 F hF).2.2.2.1
  -- facet 3 is tangent to A
  have eq3 : ∀ v : Fin 7, (v = 4 ∨ v = 5) → F.f 3 (x v) = 0 := by
    intro v hv; rcases hv with rfl | rfl
    · exact F.zero 3 4 (by decide)
    · exact F.zero 3 5 (by decide)
  have rel : ∀ v : Fin 7, F.f 3 (x v) = 0 →
      F.f 3 (x v) - F.f 3 (x 1) = Yf x v 0 * (F.f 3 (x 0) - F.f 3 (x 1)) +
        Yf x v 1 * (F.f 3 (x 2) - F.f 3 (x 1)) + Yf x v 2 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    intro v _
    have := congrArg (fun w => ⟪F.N 3, w⟫) (hxY F v)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    exact this
  have r4 := rel 4 (eq3 4 (Or.inl rfl))
  have r5 := rel 5 (eq3 5 (Or.inr rfl))
  have h30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  rw [eq3 4 (Or.inl rfl), h30, hA] at r4
  rw [eq3 5 (Or.inr rfl), h30, hd1] at r5
  set β := F.f 3 (x 2) - F.f 3 (x 1) with hβ
  set γ := F.f 3 (x 6) - F.f 3 (x 1) with hγ
  have hβ0 : β = 0 := by
    have e1 : Yf x 4 1 * β + Yf x 4 2 * γ = 0 := by linarith
    have e2 : Yf x 5 1 * β + Yf x 5 2 * γ = 0 := by linarith
    have : (Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1) * β = 0 := by linear_combination Yf x 4 2 * e2 - Yf x 5 2 * e1
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hdet.ne'
    · exact h2
  have hγ0 : γ = 0 := by
    have e1 : Yf x 4 1 * β + Yf x 4 2 * γ = 0 := by linarith
    rw [hβ0] at e1
    have : Yf x 4 2 * γ = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hcc.ne'
    · exact h2
  have hg := gG_pos F
  have hF3 : Fv F 3 (Hh x) ≤ 0 := by
    rcases redAC2D4 F h with hA' | hC | hD
    · have hR5 : 1 ≤ R5 x := hA'
      have hmu : muG x = 0 := by simp [muG, hi0, hj0]
      have hH : Hh x ≤ 0 := by
        have : 0 ≤ Yf x 5 1 + Yf x 5 2 - 1 := by
          unfold R5 at hR5; rw [hmu, hd1] at hR5; linarith
        unfold Hh; rw [hd1]; linarith
      have hz := (gram_rows F (Hh x)).1
      rw [hi0, hj0] at hz
      have hz' : gG x * aZ x (Hh x) = Hh x := by linarith
      have ha : aZ x (Hh x) ≤ 0 := by
        by_contra hpos; push Not at hpos
        nlinarith [mul_pos hg hpos]
      rw [Fv_eq, h30, ← hβ, ← hγ, hβ0, hγ0]
      have h31 := F.neg 3 1 (by decide)
      nlinarith [mul_nonneg (neg_nonneg.2 h31.le) (neg_nonneg.2 ha)]
    · exact absurd hC.2.2 (by rw [hp1, hd1]; exact lt_irrefl _)
    · exact hD.1.2.1.le
  exact Minimality.Lem256.lem256_core F hF hO hA.le hD4 hF3


/-- the simultaneous tie `p = d = 1` is empty: `pg2a` gives `Orth235`, whose rows give `d < p`. -/
theorem pd11_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t)
    (hp1 : Yf x 3 0 = 1) (hd1 : Yf x 5 0 = 1) : False := by
  have hO := pg2a_orth x F s t h hp1 hd1
  have := (A43.orth235_rows F h.1 h.2.1 hO).2.1
  rw [hp1, hd1] at this
  exact lt_irrefl _ this


/-! ## (3), (4): the glue; the two hand items stay hypotheses -/

/-- `OrthSplitPar` needs no `PgCtx`: `H38Facts`, `Open38` and `Orth235` carry all the A43 inputs
(`orth235_rows`, `hdata`, `rim_u`, `k6_lt`, `orth_basic` take exactly these). -/
def OrthSplitParW : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Facts x F s t →
  Open38 x → Orth235 x F → Gen.SplitAny F ∨ A48.ParEdge x

theorem orthSplitPar_of_W (h : OrthSplitParW) : A48.OrthSplitPar :=
  fun x F s t C hO => h x F s t C.hF C.hO hO

/-- on `H38Res4` with `d <= p`: a split closes it, or the parallel-edge stratum. -/
theorem h38_split_or_par (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (h : H38Res4 x F s t) (hpd : Yf x 5 0 ≤ Yf x 3 0) :
    Gen.SplitAny F ∨ A48.ParEdge x := by
  by_cases h11 : Yf x 3 0 = 1 ∧ Yf x 5 0 = 1
  · exact (pd11_false F h h11.1 h11.2).elim
  · exact A48.pg_split_or_par h2 (orthSplitPar_of_W hW) F (PgAsm.pgCtxOf x F s t h hpd h11)

/-- root leaf (c1), no `¬ SplitAny` hypothesis (derived from `CoreRestDomain`), `p = d = 1` handled. -/
theorem c1_leaf' (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes)
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t) (hpd : Yf x 5 0 ≤ Yf x 3 0) : False := by
  by_cases h11 : Yf x 3 0 = 1 ∧ Yf x 5 0 = 1
  · exact pd11_false F h h11.1 h11.2
  · exact A48.c1_leaf h2 (orthSplitPar_of_W hW) hres F h hpd h11
      (noSplit_of_dom F (h38_dom h.1))

/-- root leaf (f), no `¬ SplitAny` hypothesis. -/
theorem f_leaf' (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes)
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) : False := by
  have C' := FEndPg.pgCtx_of_fctx F C (SwOpen.swOpen38 x F s t C)
  exact A48.pg_false h2 (orthSplitPar_of_W hW) hres F C' (noSplit_of_dom F (h38_dom C'.hF))

/-- root v80 form of leaf (c1). -/
theorem c1_root (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t → Yf x 5 0 ≤ Yf x 3 0 →
      (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x) → False :=
  fun _ F _ _ h hpd _ => c1_leaf' h2 hW hres F h hpd

/-- root v80 form of leaf (f). -/
theorem f_root (h2 : A48.N8ZeroSplit) (hW : OrthSplitParW) (hres : A48.ParRes) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      (A41f2.FCtx x F s t ∧ (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x)) → False :=
  fun _ F _ _ h => f_leaf' h2 hW hres F h.1

end Minimality.A48b
