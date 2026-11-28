module

public import Minimality.Type24OffOB1J64
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the two `64` tie letters of OSPEC29 (job OSPEC33)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2u.  `J64Lt` (Type24OffOB1J64.lean) left two letters on the `64` tie
(`x 6 - x 4 ⊥ e4, e5`, so `x 6 - x 4 ∥ N3`):

* **obtuse** (angle `0 4 3` obtuse): `Δ235 = 0`, angle `4 3 5` not acute, `Δ025 ≤ 0` (`Δt = f_t(x 4) - f_t(x 6)`).
  The face-on view `(N3, x 0 - x 4, x 3 - x 4)` (view 3) is a lex cell when `Δ025 < 0` (`lexAny_of_j64V3`): every
  facet but `0345` is down (`235` at level 2 because `t < 1`, `j64_t_lt_one`: from the obtuse angle `0 4 3` and the
  non-acute angle `4 3 5` via `(s + t - 1) (x 0 - x 4) = (1 - t) (x 4 - x 3) + t (x 5 - x 3)`), rim `0 4 3 5`.  Left:
  `Δ025 = Δ235 = 0`, i.e. the edge `2 5` parallel to `4 6` (codim 4).
* **acute** (angle `0 4 3` acute, `a4 > 1`, `t > 1`, `236` not down in the K0 view): the side view
  `(x 3 - x 4, N3, x 4 - x 5)` is a lex cell under `J64SideOK` (`lexAny_of_j64Side`): `016` down at level 1 (the one
  sign it needs), `012` and `126` off level-1 zero, and per facet pattern one rim clause.  `046` is down, `235 236`
  up at level 1, `0345` up at level 2, `346` up at level 3 (automatic); `012` up forces `025` up (`j64_phiS`, the fan
  identity at `0` along `x 3 - x 4`).  The K0 `236` letter is NOT used: it is not sufficient (exact valid points
  with it and a failing side-view rim exist, closed by other views; section 2u).
Residue: `J64LtB` (both letters narrowed), `Q45ResWR8 = Q45ResWR5 ∧ J64LtB F ∧ J64LtB (π24 F)`, **`OpenSpecialR8`**
(`openSpecialR8_iff_R5`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section J64B
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ### The fan identity at `0` along `x 3 - x 4` -/

/-- **`012` up along `x 3 - x 4` forces `025` up** (`016` down): the fan identity of `j64_phi` (`Φ ≡ 0`) evaluated
at `x 3` and `x 4`: `c2 g2 = c0 g0 - c1 g1` with `g_t = f_t(x 3) - f_t(x 4)`, `c0, c1, c2 < 0`. -/
theorem j64_phiS (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ F.f 0 (x 3) - F.f 0 (x 4))
    (h1 : F.f 1 (x 3) - F.f 1 (x 4) < 0) : 0 < F.f 2 (x 3) - F.f 2 (x 4) := by
  have T := M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have e05 := M4.fac_eval F 0 5
  have e15 := M4.fac_eval F 1 5
  have e25 := M4.fac_eval F 2 5
  have e35 := M4.fac_eval F 3 5
  have e04 := M4.fac_eval F 0 4
  have e14 := M4.fac_eval F 1 4
  have e24 := M4.fac_eval F 2 4
  have e34 := M4.fac_eval F 3 4
  have e03 := M4.fac_eval F 0 3
  have e13 := M4.fac_eval F 1 3
  have e23 := M4.fac_eval F 2 3
  have e33 := M4.fac_eval F 3 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e05 e04 e03
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e15 e14 e13
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e25 e24 e23
  rw [F.zero 2 5 (by decide)] at e25
  rw [F.zero 3 0 (by decide)] at e35 e34 e33
  rw [F.zero 3 5 (by decide)] at e35
  rw [F.zero 3 4 (by decide)] at e34
  rw [F.zero 3 3 (by decide)] at e33
  set a1 := F.f 0 (x 5); set a2 := F.f 1 (x 5); set a3 := F.f 2 (x 1); set a4 := F.f 3 (x 2)
  set a5 := F.f 1 (x 2); set a6 := F.f 3 (x 1)
  have p1 : a1 < 0 := F.neg 0 5 (by decide)
  have p2 : a2 < 0 := F.neg 1 5 (by decide)
  have p3 : a3 < 0 := F.neg 2 1 (by decide)
  have p4 : a4 < 0 := F.neg 3 2 (by decide)
  have p5 : a5 < 0 := F.neg 1 2 (by decide)
  have p6 : a6 < 0 := F.neg 3 1 (by decide)
  have h6 : oblX6 x 5 * (a6 * a5 * a1 * F.f 2 (x 6) - a3 * a4 * a2 * F.f 0 (x 6) -
      a3 * a5 * a1 * F.f 3 (x 6)) = 0 := by
    linear_combination -(a6 * a5 * a1) * e25 + (a3 * a4 * a2) * e05 - (a3 * a4 * a1) * e15 + (a3 * a5 * a1) * e35
  have h6' := (mul_eq_zero.mp h6).resolve_left hc5.ne'
  have h4 : a6 * a5 * a1 * F.f 2 (x 4) - a3 * a4 * a2 * F.f 0 (x 4) + a3 * a4 * a1 * F.f 1 (x 4) = 0 := by
    linear_combination (a6 * a5 * a1) * e24 - (a3 * a4 * a2) * e04 + (a3 * a4 * a1) * e14 - (a3 * a5 * a1) * e34 +
      oblX6 x 4 * h6'
  have h3 : a6 * a5 * a1 * F.f 2 (x 3) - a3 * a4 * a2 * F.f 0 (x 3) + a3 * a4 * a1 * F.f 1 (x 3) = 0 := by
    linear_combination (a6 * a5 * a1) * e23 - (a3 * a4 * a2) * e03 + (a3 * a4 * a1) * e13 - (a3 * a5 * a1) * e33 +
      oblX6 x 3 * h6'
  have hc2 : a6 * a5 * a1 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p6 p5) p1
  have hc0 : a3 * a4 * a2 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p3 p4) p2
  have hc1 : a3 * a4 * a1 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p3 p4) p1
  have key : (a6 * a5 * a1) * (F.f 2 (x 3) - F.f 2 (x 4)) =
      (a3 * a4 * a2) * (F.f 0 (x 3) - F.f 0 (x 4)) - (a3 * a4 * a1) * (F.f 1 (x 3) - F.f 1 (x 4)) := by
    linear_combination h3 - h4
  have q0 : (a3 * a4 * a2) * (F.f 0 (x 3) - F.f 0 (x 4)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0.le h0
  have q1 : 0 < (a3 * a4 * a1) * (F.f 1 (x 3) - F.f 1 (x 4)) := mul_pos_of_neg_of_neg hc1 h1
  by_contra hc; push Not at hc
  have : 0 ≤ (a6 * a5 * a1) * (F.f 2 (x 3) - F.f 2 (x 4)) := mul_nonneg_of_nonpos_of_nonpos hc2.le hc
  linarith

/-- A triple is not lex-positive together with its negative. -/
theorem lexPos3_not_both {a b c : ℝ} (h : LexPos3 a b c) (h' : LexPos3 (-a) (-b) (-c)) : False := by
  rcases h with h | ⟨ha, h | ⟨hb, h⟩⟩ <;> rcases h' with h' | ⟨ha', h' | ⟨hb', h'⟩⟩ <;> linarith

/-! ### The obtuse letter: view 3 `(N3, x 0 - x 4, x 3 - x 4)` -/

/-- **`t < 1` from the obtuse angle `0 4 3` and the non-acute angle `4 3 5`**: `(s + t - 1) (x 0 - x 4) =
(1 - t) (x 4 - x 3) + t (x 5 - x 3)`, paired with `x 3 - x 4`. -/
theorem j64_t_lt_one (F : S0xFac 9 s0x_S24 x) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (h435 : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0) {s t : ℝ} (ht0 : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : t < 1 := by
  have hx3 : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hdec]; abel
  have hv : (s + t - 1) • (x 0 - x 4) = (1 - t) • (x 4 - x 3) + t • (x 5 - x 3) := by
    rw [hx3]; module
  have e := congrArg (fun w => ⟪w, x 3 - x 4⟫) hv
  simp only [inner_add_left, real_inner_smul_left] at e
  have hn : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have e1 : ⟪x 4 - x 3, x 3 - x 4⟫ = -⟪x 4 - x 3, x 4 - x 3⟫ := by
    rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right]
  have e2 : ⟪x 5 - x 3, x 3 - x 4⟫ = -⟪x 4 - x 3, x 5 - x 3⟫ := by
    rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, real_inner_comm]
  rw [e1, e2] at e
  by_contra hc; push Not at hc
  have : (s + t - 1) * ⟪x 0 - x 4, x 3 - x 4⟫ < 0 := mul_neg_of_pos_of_neg (by linarith) hob
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hn.le, mul_nonneg ht0.le (neg_nonneg.mpr h435)]

/-- `235` along `x 0 - x 4`: `(s + t - 1) ⟪N6, x 0 - x 4⟫ = (1 - t) f6(x 4)`, negative for `t < 1`. -/
theorem j64_n6_04 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hst : 1 < s + t) (ht1 : t < 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
  have h3 := congrArg (fun v => ⟪F.N 6, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 6 3 0, F.inner_sub 6 4 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide),
    F.zero 6 5 (by decide)] at h3
  rw [F.inner_sub 6 0 4]
  have q4 := F.neg 6 4 (by decide)
  have key : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = (1 - t) * F.f 6 (x 4) := by linear_combination h3
  have : (1 - t) * F.f 6 (x 4) < 0 := mul_neg_of_pos_of_neg (by linarith) q4
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) hc]

/-- Rim `0 4 3 5` of view 3 (`0345` up, every other facet down). -/
def rimV3 : ZMod 4 → Fin 7 := ![0, 4, 3, 5]
def UV3 : Finset (Fin 9) := {3}
def DnV3 : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7, 8}

/-- **View 3 on the obtuse `64` tie with `Δ235 = 0` is a lex cell** when `Δ025 < 0` and the angle `4 3 5` is not
acute: `(N3, x 0 - x 4, x 3 - x 4)`, rim `0 4 3 5` (`3 < 4 < 0` at level 2).  `012` is down at level 1 (`j64_phi`),
`016 126 236` too (`j64_dn_of_6`), `025` by `Δ025 < 0`; `046 235 346` are perpendicular to the face, `235` down at
level 2 (`j64_n6_04`, `t < 1`), `346` at level 2, `046` at level 3 (membership). -/
theorem lexAny_of_j64V3 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0) (h435 : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) = 0) (h2 : F.f 2 (x 4) - F.f 2 (x 6) < 0) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨p4, p8⟩ := j64_perp F h4 h5
  have ht1 := j64_t_lt_one F hob h435 ht0 hst hdec
  have d0 : ⟪F.N 0, F.N 3⟫ < 0 := by
    refine j64_sign_neg F h4 h5 ?_
    by_contra hc; push Not at hc
    linarith [j64_phi F hc]
  have r34 : ⟪x 3, x 0 - x 4⟫ < ⟪x 4, x 0 - x 4⟫ := by
    have : ⟪x 3 - x 4, x 0 - x 4⟫ < 0 := by rw [real_inner_comm]; exact hob
    rw [inner_sub_left] at this; linarith
  exact lexAny_of_view F ![.nrm 3 true, .pair 0 4, .pair 3 4] 0 rimV3 UV3 DnV3
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .zero), (5, 0, .neg), (6, 0, .zero), (6, 1, .neg),
      (7, 0, .neg), (8, 0, .zero)]
    ⟨d0, j64_dn_of_6 F h4 h5 (t := 1) (by decide) (by decide), j64_sign_neg F h4 h5 h2, p4,
      j64_dn_of_6 F h4 h5 (t := 5) (by decide) (by decide), j64_sign_zero F h4 h5 h6,
      j64_n6_04 F hst ht1 hdec, j64_dn_of_6 F h4 h5 (t := 7) (by decide) (by decide), p8⟩
    [[(3, 4, 1, .neg)]] r34 [] trivial [] trivial (by decide)

/-! ### The acute letter: the side view `(x 3 - x 4, N3, x 4 - x 5)` -/

/-- `025` lex-up in the side view (its level 3 is `f025(x 4) < 0`, so it is never edge-on). -/
def J64U2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  LexPos3 ⟪F.N 2, x 3 - x 4⟫ ⟪F.N 2, F.N 3⟫ ⟪F.N 2, x 4 - x 5⟫

/-- **The side-view conditions** (`D v = ⟪x v, x 3 - x 4⟫`, `g_t = f_t(x 3) - f_t(x 4)`): `016` down at level 1,
`012` and `126` not edge-on at level 1, not (`012` down, `025` down, `126` up), and the rim clause of the patterns
`0 1 2 6 4` (`012` up, `126` down), `0 4 6 2 5` (`012 025 126` down), `0 2 1 6 4` (`012` down, `025 126` up). -/
def J64SideOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 1 (x 3) < F.f 1 (x 4) ∧ F.f 0 (x 3) ≠ F.f 0 (x 4) ∧ F.f 5 (x 3) ≠ F.f 5 (x 4) ∧
  ¬ (F.f 0 (x 3) < F.f 0 (x 4) ∧ ¬ J64U2 F ∧ F.f 5 (x 4) < F.f 5 (x 3)) ∧
  (F.f 0 (x 4) < F.f 0 (x 3) → F.f 5 (x 3) < F.f 5 (x 4) →
    ⟪x 0, x 3 - x 4⟫ < ⟪x 1, x 3 - x 4⟫ ∨ ⟪x 2, x 3 - x 4⟫ < ⟪x 1, x 3 - x 4⟫ ∨
      ⟪x 2, x 3 - x 4⟫ < ⟪x 6, x 3 - x 4⟫) ∧
  (F.f 0 (x 3) < F.f 0 (x 4) → ¬ J64U2 F → F.f 5 (x 3) < F.f 5 (x 4) →
    ⟪x 0, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ ∨ ⟪x 2, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ ∨
      ⟪x 2, x 3 - x 4⟫ < ⟪x 6, x 3 - x 4⟫) ∧
  (F.f 0 (x 3) < F.f 0 (x 4) → J64U2 F → F.f 5 (x 4) < F.f 5 (x 3) →
    ⟪x 0, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫ ∨ ⟪x 1, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫ ∨
      ⟪x 1, x 3 - x 4⟫ < ⟪x 6, x 3 - x 4⟫)

def rimS1 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
def US1 : Finset (Fin 9) := {0, 2, 3, 5, 6, 7, 8}
def DnS1 : Finset (Fin 9) := {1, 4}
def rimS2 : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 4]
def US2 : Finset (Fin 9) := {0, 2, 3, 6, 7, 8}
def DnS2 : Finset (Fin 9) := {1, 4, 5}
def rimS3 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def US3 : Finset (Fin 9) := {2, 3, 6, 7, 8}
def DnS3 : Finset (Fin 9) := {0, 1, 4, 5}
def rimS4 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def US4 : Finset (Fin 9) := {3, 6, 7, 8}
def DnS4 : Finset (Fin 9) := {0, 1, 2, 4, 5}
def rimS5 : ZMod 5 → Fin 7 := ![0, 2, 1, 6, 4]
def US5 : Finset (Fin 9) := {2, 3, 5, 6, 7, 8}
def DnS5 : Finset (Fin 9) := {0, 1, 4}

/-- **The side view on the acute `64` tie is a lex cell under `J64SideOK`**: `(x 3 - x 4, N3, x 4 - x 5)`; the rim
runs `6 < 4 < 0` (`6` below `4` at level 2 on the tie, `4 < 0` by the acute angle `0 4 3`). -/
theorem lexAny_of_j64Side (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hac : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) (hS : J64SideOK F) :
    Gen.LexAny F := by
  obtain ⟨s, t, -, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨-, p8⟩ := j64_perp F h4 h5
  obtain ⟨h1, h0ne, h5ne, h6x, cP2, cP4, cP5⟩ := hS
  have n1 : ⟪F.N 1, x 3 - x 4⟫ < 0 := by rw [F.inner_sub 1 3 4]; linarith
  -- 6 and 4 tied at level 1, 4 < 0 at level 1
  have e64 : ⟪x 6, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ := by
    have hd : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    have : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by
      rw [hd, hdec, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, h4, h5]
      ring
    rw [inner_sub_left] at this; linarith
  have r40 : ⟪x 4, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ := by
    have := hac; rw [inner_sub_left] at this; linarith
  -- the 025 dichotomy (level 3 is f2(x 4) < 0)
  have t2 : J64U2 F ∨ LexPos3 (-⟪F.N 2, x 3 - x 4⟫) (-⟪F.N 2, F.N 3⟫) (-⟪F.N 2, x 4 - x 5⟫) := by
    have c2 : 0 < -⟪F.N 2, x 4 - x 5⟫ := by
      rw [F.inner_sub 2 4 5, F.zero 2 5 (by decide)]; linarith [F.neg 2 4 (by decide)]
    rcases lexPos3_or_neg c2 with h | h
    · right; exact h
    · left; simp only [neg_neg] at h; exact h
  rcases lt_or_gt_of_ne h0ne with g0 | g0 <;> rcases lt_or_gt_of_ne h5ne with g5 | g5
  · -- 012 down, 126 down
    have n0 : ⟪F.N 0, x 3 - x 4⟫ < 0 := by rw [F.inner_sub 0 3 4]; linarith
    have n5 : ⟪F.N 5, x 3 - x 4⟫ < 0 := by rw [F.inner_sub 5 3 4]; linarith
    rcases t2 with u2 | d2
    · exact lexAny_of_view F ![.pair 3 4, .nrm 3 true, .pair 4 5] 0 rimS3 US3 DnS3
        [(0, 0, .neg), (1, 0, .neg), (5, 0, .neg), (8, 1, .zero)] ⟨n0, n1, n5, p8⟩
        [[(6, 4, 0, .zero)], [(4, 0, 0, .neg)]] ⟨e64, r40⟩ [(2, true)] u2 [] trivial (by decide)
    · exact lexAny_of_view F ![.pair 3 4, .nrm 3 true, .pair 4 5] 0 rimS4 US4 DnS4
        [(0, 0, .neg), (1, 0, .neg), (5, 0, .neg), (8, 1, .zero)] ⟨n0, n1, n5, p8⟩
        [[(6, 4, 0, .zero)], [(4, 0, 0, .neg)], [(0, 5, 0, .neg), (2, 5, 0, .neg), (2, 6, 0, .neg)]]
        ⟨e64, r40, cP4 g0 (fun h => lexPos3_not_both h d2) g5⟩
        [(2, false)] d2 [] trivial (by decide)
  · -- 012 down, 126 up
    have n0 : ⟪F.N 0, x 3 - x 4⟫ < 0 := by rw [F.inner_sub 0 3 4]; linarith
    have n5 : 0 < ⟪F.N 5, x 3 - x 4⟫ := by rw [F.inner_sub 5 3 4]; linarith
    rcases t2 with u2 | d2
    · exact lexAny_of_view F ![.pair 3 4, .nrm 3 true, .pair 4 5] 0 rimS5 US5 DnS5
        [(0, 0, .neg), (1, 0, .neg), (5, 0, .pos), (8, 1, .zero)] ⟨n0, n1, n5, p8⟩
        [[(6, 4, 0, .zero)], [(4, 0, 0, .neg)], [(0, 2, 0, .neg), (1, 2, 0, .neg), (1, 6, 0, .neg)]]
        ⟨e64, r40, cP5 g0 u2 g5⟩ [(2, true)] u2 [] trivial (by decide)
    · exact absurd ⟨g0, fun h => lexPos3_not_both h d2, g5⟩ h6x
  · -- 012 up, 126 down
    have n0 : 0 < ⟪F.N 0, x 3 - x 4⟫ := by rw [F.inner_sub 0 3 4]; linarith
    have n5 : ⟪F.N 5, x 3 - x 4⟫ < 0 := by rw [F.inner_sub 5 3 4]; linarith
    have n2 : 0 < ⟪F.N 2, x 3 - x 4⟫ := by
      rw [F.inner_sub 2 3 4]; exact j64_phiS F (by linarith) (by linarith)
    exact lexAny_of_view F ![.pair 3 4, .nrm 3 true, .pair 4 5] 0 rimS2 US2 DnS2
      [(0, 0, .pos), (1, 0, .neg), (2, 0, .pos), (5, 0, .neg), (8, 1, .zero)] ⟨n0, n1, n2, n5, p8⟩
      [[(6, 4, 0, .zero)], [(4, 0, 0, .neg)], [(0, 1, 0, .neg), (2, 1, 0, .neg), (2, 6, 0, .neg)]]
      ⟨e64, r40, cP2 g0 g5⟩ [] trivial [] trivial (by decide)
  · -- 012 up, 126 up
    have n0 : 0 < ⟪F.N 0, x 3 - x 4⟫ := by rw [F.inner_sub 0 3 4]; linarith
    have n5 : 0 < ⟪F.N 5, x 3 - x 4⟫ := by rw [F.inner_sub 5 3 4]; linarith
    have n2 : 0 < ⟪F.N 2, x 3 - x 4⟫ := by
      rw [F.inner_sub 2 3 4]; exact j64_phiS F (by linarith) (by linarith)
    exact lexAny_of_view F ![.pair 3 4, .nrm 3 true, .pair 4 5] 0 rimS1 US1 DnS1
      [(0, 0, .pos), (1, 0, .neg), (2, 0, .pos), (5, 0, .pos), (8, 1, .zero)] ⟨n0, n1, n2, n5, p8⟩
      [[(6, 4, 0, .zero)], [(4, 0, 0, .neg)]] ⟨e64, r40⟩ [] trivial [] trivial (by decide)

end J64B

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section J64BRes
open Minimality.LexCell

/-! ### The residue: the narrowed `64` tie letters -/

/-- What a point without a lex cell satisfies on the `64` tie (narrowing `J64Lt`): at an obtuse angle `0 4 3` the
special position `Δ235 = Δ025 = 0` (the edge `2 5` parallel to `4 6`) with the angle `4 3 5` not acute; at an acute
angle with `a4 > 1` the `J64Lt` letter (`t > 1`, `236` not down in the K0 view) and the side view failing
(`¬ J64SideOK`). -/
def J64LtB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 →
    (⟪x 0 - x 4, x 3 - x 4⟫ < 0 →
      F.f 6 (x 4) - F.f 6 (x 6) = 0 ∧ ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0 ∧ F.f 2 (x 4) - F.f 2 (x 6) = 0) ∧
    (0 < ⟪x 0 - x 4, x 3 - x 4⟫ → 1 < oblX0 x 4 → ∀ s t : ℝ, 0 < s → 0 < t → 1 < s + t →
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → 1 < t ∧ ¬ K0Dn F 7 ∧ ¬ J64SideOK F)

/-- **Without a lex cell the narrowed `64` tie letters hold** (`j64Lt_of`, `lexAny_of_j64V3`, `lexAny_of_j64Side`). -/
theorem j64LtB_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64LtB F := by
  intro h4 h5
  have hO := j64Lt_of F hL h4 h5
  refine ⟨fun hob => ?_, fun hac ha4 s t hs ht hst hdec => ?_⟩
  · obtain ⟨h6, h435, h2⟩ := hO.1 hob
    refine ⟨h6, h435, ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact absurd (lexAny_of_j64V3 F h4 h5 hob h435 h6 h2) hL
    · exact h2
  · obtain ⟨ht1, h7⟩ := hO.2 hac ha4 s t hs ht hst hdec
    exact ⟨ht1, h7, fun hS => hL (lexAny_of_j64Side F h4 h5 hac hS)⟩

/-- `Q45ResWR5` with the narrowed `64` tie letters and their mirror (the `52` tie, `π24`). -/
def Q45ResWR8 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR5 F ∧ J64LtB F ∧ J64LtB (Sym.sym24 F)

/-- **On the hole, `Q45ResWR5 ⊆ Q45ResWR8`** (`LexAny` is excluded by `HoleFull`). -/
theorem q45ResWR8_of_R5 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR5 F) (hF : HoleFull x F) : Q45ResWR8 F :=
  ⟨hr, j64LtB_of F hF.1.2.2.2.1, j64LtB_of (Sym.sym24 F) (fun h => hF.1.2.2.2.1 (Sym.lexAny_sym F h))⟩

/-- [OPEN] **The special piece with the narrowed `64` / `52` tie letters, Rupert form**: `OpenSpecialR5` with
`Q45ResWR8` in place of `Q45ResWR5` (equivalent to it: `openSpecialR8_iff_R5`). -/
def OpenSpecialR8 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR8 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR8 ↔ OpenSpecialR5` (`q45ResWR8_of_R5`; the other direction is `Q45ResWR8 ⊆ Q45ResWR5`). -/
theorem openSpecialR8_iff_R5 : OpenSpecialR8 ↔ OpenSpecialR5 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR8_of_R5 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR8 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R8 (h : OpenSpecialR8) : OpenSpecialQU :=
  openSpecialQU_of_R5 (openSpecialR8_iff_R5.1 h)

/-- [PROVED] Generic + special (narrowed `64` / `52` tie letters) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R8 (h1 : OpenOB1) (h2 : OpenSpecialR8) : Open24Rupert :=
  open24Rupert_of_split_R5 h1 (openSpecialR8_iff_R5.1 h2)

end J64BRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR8` (OSPEC33). -/
theorem open24Rupert_of_cellCoverEmpty28_R8 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR8) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R5 hN (OSpec.openSpecialR8_iff_R5.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR8`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R8 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR8) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R5 hN (OSpec.openSpecialR8_iff_R5.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR8`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R8 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR8) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R5 hN (OSpec.openSpecialR8_iff_R5.1 hS)

end Minimality.T24.Cell
