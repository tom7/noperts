module

public import Minimality.CircleH
public import Minimality.GenQuad

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CircleHClose

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell Minimality.CircleH

/-- Sector 2 pentagon rim `0-1-2-3-4`. -/
def cH_s2 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

/-- Sector 3 (mirror) pentagon rim `0-1-6-3-5`. -/
def cH_s3 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-- Sector 2 star-of-5 4-rim `0-4-3-2`. -/
def cH_s2_star : ZMod 4 → Fin 7 := ![0, 4, 3, 2]

/-- Sector 3 (mirror) star-of-4 4-rim `0-5-3-6`. -/
def cH_s3_star : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

private theorem cH_s2_inj : Function.Injective cH_s2 := by decide
private theorem cH_s3_inj : Function.Injective cH_s3 := by decide
private theorem cH_s2_star_inj : Function.Injective cH_s2_star := by decide
private theorem cH_s3_star_inj : Function.Injective cH_s3_star := by decide

private theorem cH_s2_cyc :
    S0xCycUD s0x_S24 cH_s2 {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide +kernel
private theorem cH_s3_cyc :
    S0xCycUD s0x_S24 cH_s3 {0, 2, 5, 6, 7} {1, 3, 4, 8} := by decide +kernel
private theorem cH_s2_star_cyc :
    S0xCycUD s0x_S24 cH_s2_star {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide +kernel
private theorem cH_s3_star_cyc :
    S0xCycUD s0x_S24 cH_s3_star {0, 1, 2, 5, 6, 7} {3, 4, 8} := by decide +kernel

private theorem robUniLex_of_robUni_fst {k : ℕ} {z w u : ZMod k → ℝ} (hz : RobUni z) :
    RobUniLex (fun i => (z i, w i, u i)) := by
  intro B b c d hb hbc hcd hd
  have h := hz B b c d hb hbc hcd hd
  simp only [LexLt3, LexPos3, sub_pos]
  by_contra hn
  simp only [not_or] at hn
  exact h ⟨not_lt.mp hn.1.1, not_lt.mp hn.2.1.1, not_lt.mp hn.2.2.1.1, not_lt.mp hn.2.2.2.1⟩

private theorem n7_tilt_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 7, x 2 - x 1⟫ := by
  rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub, neg_pos]
  exact F.neg 7 1 (by decide)

/-- Circle H Sector 2 pentagon closer (`α < 0 < β, α + β < 0`, rim `0-1-2-3-4`):
with `N0 < 0, N2 < 0, N3 < 0` at `v(α, β)` and `RobUni` depths along `0-1-2-3-4`,
tilt `d1 = x 2 - x 1` (putting facet `7 = 236` in `U`) yields `Minimality.Gen.LexAny F`. -/
theorem lexAny_of_circleH_s2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hα : α < 0) (hβ : 0 < β) (hαβ : α + β < 0)
    (h0 : ⟪F.N 0, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (h2 : ⟪F.N 2, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (h3 : ⟪F.N 3, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (hU : RobUni (fun i => ⟪x (cH_s2 i), α • (x 3 - x 6) + β • (x 3 - x 2)⟫)) :
    Minimality.Gen.LexAny F := by
  set v := α • (x 3 - x 6) + β • (x 3 - x 2)
  obtain ⟨h7, h1, h4, h5, h6, h8⟩ := circleH_sector2 F hα hβ hαβ
  have ht := n7_tilt_pos F
  refine ⟨5, inferInstance, cH_s2, {1, 4, 5, 7, 8}, {0, 2, 3, 6}, v, x 2 - x 1, 0,
    by norm_num, cH_s2_inj, cH_s2_cyc, ?_, ?_, robUniLex_of_robUni_fst hU⟩
  · intro t htU
    fin_cases t <;> simp at htU ⊢
    · exact Or.inl h1
    · exact Or.inl h4
    · exact Or.inl h5
    · exact Or.inr ⟨h7, Or.inl ht⟩
    · exact Or.inl h8
  · intro t htD
    fin_cases t <;> simp at htD ⊢
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- Circle H Sector 3 (mirror) pentagon closer (`β < 0 < α, α + β < 0`, rim `0-1-6-3-5`):
with `N1 < 0, N4 < 0, N3 < 0` at `v(α, β)` and `RobUni` depths along `0-1-6-3-5`,
tilt `d1 = x 2 - x 1` (putting facet `7 = 236` in `U`) yields `Minimality.Gen.LexAny F`. -/
theorem lexAny_of_circleH_s3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hβ : β < 0) (hα : 0 < α) (hαβ : α + β < 0)
    (h1 : ⟪F.N 1, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (h3 : ⟪F.N 3, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (h4 : ⟪F.N 4, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (hU : RobUni (fun i => ⟪x (cH_s3 i), α • (x 3 - x 6) + β • (x 3 - x 2)⟫)) :
    Minimality.Gen.LexAny F := by
  set v := α • (x 3 - x 6) + β • (x 3 - x 2)
  obtain ⟨h7, h0, h2, h5, h6, h8⟩ := circleH_sector3 F hβ hα hαβ
  have ht := n7_tilt_pos F
  refine ⟨5, inferInstance, cH_s3, {0, 2, 5, 6, 7}, {1, 3, 4, 8}, v, x 2 - x 1, 0,
    by norm_num, cH_s3_inj, cH_s3_cyc, ?_, ?_, robUniLex_of_robUni_fst hU⟩
  · intro t htU
    fin_cases t <;> simp at htU ⊢
    · exact Or.inl h0
    · exact Or.inl h2
    · exact Or.inl h5
    · exact Or.inl h6
    · exact Or.inr ⟨h7, Or.inl ht⟩
  · intro t htD
    fin_cases t <;> simp at htD ⊢
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- Circle H Sector 2 star-of-5 4-rim closer (`α < 0 < β, α + β < 0`, rim `0-4-3-2`):
with `N0 > 0, N2 < 0, N3 < 0` and `RobUni` depths along `0-4-3-2`, yields `Minimality.Gen.LexAny F`. -/
theorem lexAny_of_circleH_s2_star {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hα : α < 0) (hβ : 0 < β) (hαβ : α + β < 0)
    (h0 : 0 < ⟪F.N 0, α • (x 3 - x 6) + β • (x 3 - x 2)⟫)
    (h2 : ⟪F.N 2, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (h3 : ⟪F.N 3, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (hU : RobUni (fun i => ⟪x (cH_s2_star i), α • (x 3 - x 6) + β • (x 3 - x 2)⟫)) :
    Minimality.Gen.LexAny F := by
  set v := α • (x 3 - x 6) + β • (x 3 - x 2)
  obtain ⟨h7, h1, h4, h5, h6, h8⟩ := circleH_sector2 F hα hβ hαβ
  have ht := n7_tilt_pos F
  refine ⟨4, inferInstance, cH_s2_star, {0, 1, 4, 5, 7, 8}, {2, 3, 6}, v, x 2 - x 1, 0,
    by norm_num, cH_s2_star_inj, cH_s2_star_cyc, ?_, ?_, robUniLex_of_robUni_fst hU⟩
  · intro t htU
    fin_cases t <;> simp at htU ⊢
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h4
    · exact Or.inl h5
    · exact Or.inr ⟨h7, Or.inl ht⟩
    · exact Or.inl h8
  · intro t htD
    fin_cases t <;> simp at htD ⊢
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- Circle H Sector 3 (mirror) star-of-4 4-rim closer (`β < 0 < α, α + β < 0`, rim `0-5-3-6`):
with `N1 > 0, N3 < 0, N4 < 0` and `RobUni` depths along `0-5-3-6`, yields `Minimality.Gen.LexAny F`. -/
theorem lexAny_of_circleH_s3_star {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hβ : β < 0) (hα : 0 < α) (hαβ : α + β < 0)
    (h1 : 0 < ⟪F.N 1, α • (x 3 - x 6) + β • (x 3 - x 2)⟫)
    (h3 : ⟪F.N 3, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (h4 : ⟪F.N 4, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ < 0)
    (hU : RobUni (fun i => ⟪x (cH_s3_star i), α • (x 3 - x 6) + β • (x 3 - x 2)⟫)) :
    Minimality.Gen.LexAny F := by
  set v := α • (x 3 - x 6) + β • (x 3 - x 2)
  obtain ⟨h7, h0, h2, h5, h6, h8⟩ := circleH_sector3 F hβ hα hαβ
  have ht := n7_tilt_pos F
  refine ⟨4, inferInstance, cH_s3_star, {0, 1, 2, 5, 6, 7}, {3, 4, 8}, v, x 2 - x 1, 0,
    by norm_num, cH_s3_star_inj, cH_s3_star_cyc, ?_, ?_, robUniLex_of_robUni_fst hU⟩
  · intro t htU
    fin_cases t <;> simp at htU ⊢
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl h5
    · exact Or.inl h6
    · exact Or.inr ⟨h7, Or.inl ht⟩
  · intro t htD
    fin_cases t <;> simp at htD ⊢
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)


end Minimality.CircleHClose
