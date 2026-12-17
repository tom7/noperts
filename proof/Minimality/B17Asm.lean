module

public import Minimality.B17S9
public import Minimality.B17S8
public import Minimality.B17W0
public import Minimality.B17P012
public import Minimality.B17E5
public import Minimality.Wire60

@[expose] public section

set_option autoImplicit false

/-!
# b17asm: the BoxL2 cascade assembled (S11)

`b17_residue`: on `CoreRestDomain x F s t ∧ BoxL2 x F` the cascade (E5, V36, Wzero / Wfour, P012, Wsign, F5 sectors)
leaves `B17Facts` and one of the named residue cases
* `ResD1`  : `Yf x 5 0 ≤ 1` (`d ≤ 1`),
* `ResS1`  : `1 < d`, `s = 1`,
* `ResGt`  : `1 < d`, `1 < s`, `b3 ≠ b6`, the `s > 1` survivor (34) (hence `Open38`),
* `ResLt`  : `1 < d`, `s < 1`, `b4 ≠ b6`, the `s < 1` survivor (37) (hence `Open38`),
* `ResS36` : `1 < d`, `1 < s`, `b3 = b6`,
* `ResS37` : `1 < d`, `s < 1`, `b4 = b6`.
(Stratum P0 does not occur: `b17_p012` already gives `n8.V012 < 0`.)
`strict_of_b17` : the six residue Props `⟹ A11.CrownARgt1Strict`, and the two Wire60 strict-crown leaves.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly

namespace Minimality.B17Asm

/-- Every fact the cascade has established before the F5 split. -/
def B17Facts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ BoxL2 x F ∧
  1 < Yf x 3 2 ∧ Yf x 3 1 ≤ 1 ∧ 0 < ⟪F.N 2, x 6 - x 3⟫ ∧
  -- (48), (35)
  Wire60.Surv48 x F ∧ Wire60.Surv35 x ∧
  -- Wzero / Wfour failed: `m + delta > 0` and the Schur residue is small
  0 < o5_of x * A025 x + delta012 x ∧ R17 x ≤ (rho17 x - N17 x) * P17 x ∧
  -- P012 survivor
  (0 ≤ ⟪F.N 3, V012 x⟫ ∧ ⟪F.N 8, V012 x⟫ < 0 ∧ h012 x 4 ≤ h012 x 3 ∧ h012 x 6 ≤ h012 x 3) ∧
  -- Wsign survivor, `b2 > 0`, `n7.F5 > 0`
  (0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0) ∧ 0 < ⟪x 5 - x 0, x 2 - x 0⟫ ∧ 0 < ⟪F.N 7, x 5 - x 0⟫

/-- `d ≤ 1` (`d = Yf x 5 0`). -/
def ResD1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → Yf x 5 0 ≤ 1 → False

/-- `d > 1`, `s = 1`. -/
def ResS1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → 1 < Yf x 5 0 → ⟪F.N 5, x 5 - x 0⟫ < 0 → s = 1 → False

/-- `d > 1`, `s > 1`, `b3 ≠ b6`: survivor (34), hence `Open38`. -/
def ResGt (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → 1 < Yf x 5 0 → ⟪F.N 5, x 5 - x 0⟫ < 0 → 1 < s → ⟪F.N 8, x 5 - x 0⟫ < 0 →
  ⟪x 3 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫ →
  ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ → ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ →
  ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ → ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ →
  Open38 x → False

/-- `d > 1`, `s < 1`, `b4 ≠ b6`: survivor (37), hence `Open38`. -/
def ResLt (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → 1 < Yf x 5 0 → ⟪F.N 5, x 5 - x 0⟫ < 0 → s < 1 → 0 < ⟪F.N 8, x 5 - x 0⟫ →
  ⟪x 4 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫ →
  0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ → ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫ →
  ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ → ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ →
  ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ → Open38 x → False

/-- `d > 1`, `s > 1`, `b3 = b6` (here only `F5 . v = 0`, `v = x3 - x6`). -/
def ResS36 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → 1 < Yf x 5 0 → ⟪F.N 5, x 5 - x 0⟫ < 0 → 1 < s → ⟪F.N 8, x 5 - x 0⟫ < 0 →
  ⟪x 3 - x 6, x 5 - x 0⟫ = 0 → False

/-- `d > 1`, `s < 1`, `b4 = b6` (`Stratum37`). -/
def ResS37 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → 1 < Yf x 5 0 → ⟪F.N 5, x 5 - x 0⟫ < 0 → s < 1 → 0 < ⟪F.N 8, x 5 - x 0⟫ →
  Stratum37 x → False

variable {x : Fin 7 → ℝ³}

theorem b17_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hb : BoxL2 x F) :
    B17Facts x F s t := by
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hr1 : 1 < Yf x 3 2 := Minimality.A8.r_gt_of_n7_pos hCR hb.2
  obtain ⟨hq, -, h2, -, -⟩ := Minimality.A11.crown_data_of_rgt1 hCR hr1
  have hm : 0 < o5_of x * A025 x + delta012 x := by
    by_contra h
    push Not at h
    exact hL (Minimality.B17W0.wzero_lexAny F hCR hb h)
  have hup : R17 x ≤ (rho17 x - N17 x) * P17 x := by
    by_contra h
    push Not at h
    exact hL (wfour_of_ctx F hCR hb hr1 h2 hm h)
  have hws : 0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0 := by
    rcases b17_wsign F hCR hb hm hup with h | h
    · exact absurd h hL
    · exact h
  have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := wsign_b2_pos F hCR.1 hws.1
  have hb2' : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := hb2
  have h7 := n7_F5_pos_ctx F hCR hb hm hb2'
  exact ⟨hCR, hb, hr1, hq, h2, b17_e5 hCR hb, b17_v36 hCR hb, hm, hup, b17_p012 hCR hb, hws, hb2, h7⟩

/-- **The residue disjunction.** -/
theorem b17_residue {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hb : BoxL2 x F) :
    B17Facts x F s t ∧
      (Yf x 5 0 ≤ 1 ∨
      (1 < Yf x 5 0 ∧ ⟪F.N 5, x 5 - x 0⟫ < 0 ∧
        (s = 1 ∨
        (1 < s ∧ ⟪F.N 8, x 5 - x 0⟫ < 0 ∧
          (⟪x 3 - x 6, x 5 - x 0⟫ = 0 ∨
            (⟪x 3 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫ ∧
             ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ ∧
             ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ ∧
             Open38 x))) ∨
        (s < 1 ∧ 0 < ⟪F.N 8, x 5 - x 0⟫ ∧
          (Stratum37 x ∨
            (⟪x 4 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫ ∧
             0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫ ∧
             ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
             ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ ∧ Open38 x)))))) := by
  have hF := b17_facts hCR hb
  refine ⟨hF, ?_⟩
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  by_cases hd : 1 < Yf x 5 0
  · right
    refine ⟨hd, (n5_F5_neg_iff F).2 hd, ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb2, h7⟩ := hF
    have hx3 := hCR.2.2.2.2.2.2.1
    have hs := hCR.2.2.2.2.1
    have ht := hCR.2.2.2.2.2.1
    have h5 := (n5_F5_neg_iff F).2 hd
    have hb2' : 0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by rw [real_inner_comm]; exact hb2
    obtain ⟨n8g, n8l, n8e⟩ := n8_F5_sign F hx3 ht
    rcases lt_trichotomy s 1 with h1 | h1 | h1
    · right; right
      refine ⟨h1, n8l h1, ?_⟩
      by_cases hne : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫
      · exact Or.inl hne
      · right
        obtain ⟨a, b, c, d, e⟩ := f5_survivor_lt F hx3 hs h1 ht (hst_of_fac F hx3 hs ht) h5 h7 hb2' hne hL
        exact ⟨hne, a, b, c, d, e, open38_of d e⟩
    · left; exact h1
    · right; left
      refine ⟨h1, n8g h1, ?_⟩
      by_cases hne : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫
      · left
        simp only [inner_sub_left] at hne ⊢; linarith
      · right
        obtain ⟨a, b, c, d⟩ := f5_survivor_gt F hx3 h1 ht h5 h7 hb2' hne hL
        exact ⟨hne, a, b, c, d, open38_of a b⟩
  · left; exact not_lt.1 hd

/-- **S11.** The six residue Props give `A11.CrownARgt1Strict`. -/
theorem strict_of_b17
    (h1 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResD1 x F s t)
    (h2 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS1 x F s t)
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResGt x F s t)
    (h4 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResLt x F s t)
    (h5 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS36 x F s t)
    (h6 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS37 x F s t) :
    A11.CrownARgt1Strict := by
  rw [A11.strict_iff_boxL2]
  intro x F s t hCR hb
  obtain ⟨hF, hc⟩ := b17_residue hCR hb
  rcases hc with hd | ⟨hd, h5', hc⟩
  · exact h1 x F s t hF hd
  rcases hc with hs1 | ⟨hs, h8, hc⟩ | ⟨hs, h8, hc⟩
  · exact h2 x F s t hF hd h5' hs1
  · rcases hc with e | ⟨hne, a, b, c, d, o⟩
    · exact h5 x F s t hF hd h5' hs h8 e
    · exact h3 x F s t hF hd h5' hs h8 hne a b c d o
  · rcases hc with e | ⟨hne, a, b, c, d, e, o⟩
    · exact h6 x F s t hF hd h5' hs h8 e
    · exact h4 x F s t hF hd h5' hs h8 hne a b c d e o

theorem strictNoT246_of_b17
    (h1 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResD1 x F s t)
    (h2 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS1 x F s t)
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResGt x F s t)
    (h4 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResLt x F s t)
    (h5 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS36 x F s t)
    (h6 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS37 x F s t) :
    Wire60.CrownStrictNoT246 :=
  fun x F s t hCR hq hr hk h2' h20 hA _ _ _ _ =>
    strict_of_b17 h1 h2 h3 h4 h5 h6 x F s t hCR hq hr hk h2' h20 hA

theorem strictT246Bad_of_b17
    (h1 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResD1 x F s t)
    (h2 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS1 x F s t)
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResGt x F s t)
    (h4 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResLt x F s t)
    (h5 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS36 x F s t)
    (h6 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResS37 x F s t) :
    Wire60.CrownStrictT246Bad :=
  fun x F s t hCR hq hr hk h2' h20 hA _ _ _ _ _ =>
    strict_of_b17 h1 h2 h3 h4 h5 h6 x F s t hCR hq hr hk h2' h20 hA

end Minimality.B17Asm
