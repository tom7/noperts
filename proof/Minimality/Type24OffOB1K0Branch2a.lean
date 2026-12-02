module

public import Minimality.Type24OffOB1K0Decomp
public import Minimality.Type24OffOB1K0Main

/-!
# Type 24 `K0`: Branch 2a of the K0 closer (job K0MAIN part 2, 2026-12-01)

Carbon A120 Subbranch 2a, corrected by the A120 CHECK (nopert229 notes/RISK-OFFOB1-1201.md).  On `kJ = 0` with the `S2` chord 62,
`Delta_K < 0`, `c4 > 1` and Regime I (`th6 > 0`, `th2 > 1`, division-free), the view `4:603` = lex `(x6 - x4, x4 - x0, x4 - x3)` at
vertex 4 with rim `0 2 3 4` is a lex cell: `lexAny_of_v4603_2a62'`.  The depth letters come from `k0_decomp62` and the Radon
relation `(s+t-1) w0 + w3 = s w4 + t w5` (`w_u = <x_u, e45>`).  Proofs by Haiku agents with the lean-lsp MCP tools.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.ViewGen Minimality.T24.M4 Minimality.T24.Sym Minimality.LexCell

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Levels of the view `4:603` (lex `(x6 - x4, x4 - x0, x4 - x3)`). -/
abbrev k0V4L : Fin 3 → Lev := ![.pair 6 4, .pair 4 0, .pair 4 3]

/-- Rim `0 2 3 4` (cycle order). -/
def k0Rim0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
/-- Facets up at the view (Branch 2a: facets 0, 1, 4, 5, 7, 8). -/
def k0U2a : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
/-- Facets down at the view (Branch 2a: facets 2, 3, 6). -/
def k0Dn2a : Finset (Fin 9) := {2, 3, 6}

/-- Level-0 depth comparison of two vertices as lex triples (only the first level is used). -/
theorem k0p2_lexLt_of_w (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) (h : 0 < ⟪x w - x v, x 6 - x 4⟫) :
    LexLt3 (lexZ F k0V4L ![0, 0, 0] v) (lexZ F k0V4L ![0, 0, 0] w) := by
  unfold LexLt3 LexPos3
  refine Or.inl ?_
  simp only [lexZ, k0V4L, Lev.vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [inner_sub_left] at h
  linarith

/-- **(i) Pure view lemma**: facet signs of the view and the two depth letters give `LexAny`. -/
theorem lexAny_of_v4603_2a_view (F : S0xFac 9 s0x_S24 x)
    (f0 : 0 < ⟪F.N 0, x 6 - x 4⟫) (f2 : ⟪F.N 2, x 6 - x 4⟫ < 0) (f6 : ⟪F.N 6, x 6 - x 4⟫ < 0)
    (hA : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2))
    (hB : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3)) : Gen.LexAny F :=
  lexAny_of_view F k0V4L ![0, 0, 0] k0Rim0234 k0U2a k0Dn2a [(0, 0, .pos), (2, 0, .neg), (6, 0, .neg)]
    ⟨f0, f2, f6⟩ [] trivial [] trivial [[(0, 2), (3, 2)], [(4, 0), (4, 3)]] ⟨hA, hB⟩ (by decide)

/-- **(iii) Assembly** on chord 62: the facet signs come from `k0_v4_f0`, `k0_S48_2`, `k0_S48_6`;
the two depth letters `hA0`, `hB0` are the level-0 chord-62 inequalities (to be derived, see notes). -/
theorem lexAny_of_v4603_2a62 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hD : k0DK x < 0) (hc4 : 1 < oblX6 x 4)
    (hA0 : ⟪x 0 - x 2, x 6 - x 4⟫ < 0 ∨ ⟪x 3 - x 2, x 6 - x 4⟫ < 0)
    (hB0 : 0 < ⟪x 0 - x 4, x 6 - x 4⟫ ∨ 0 < ⟪x 3 - x 4, x 6 - x 4⟫) : Gen.LexAny F := by
  have h5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  have f0 : 0 < ⟪F.N 0, x 6 - x 4⟫ := by
    rw [k0_v4_f0]; exact mul_pos_of_neg_of_neg (by linarith) (F.neg 0 6 (by decide))
  have f2 : ⟪F.N 2, x 6 - x 4⟫ < 0 := by
    have h := k0_S48_2 F hkJ
    have h' : oblX0 x 5 * ⟪F.N 2, x 6 - x 4⟫ < 0 := by
      rw [h]; exact mul_neg_of_neg_of_pos hD (neg_pos.2 (F.neg 2 6 (by decide)))
    exact neg_of_mul_neg_right h' h5.le
  have f6 : ⟪F.N 6, x 6 - x 4⟫ < 0 := by
    have h := k0_S48_6 F hkJ
    have h' : oblX0 x 5 * ⟪F.N 6, x 6 - x 4⟫ < 0 := by
      rw [h]; exact mul_neg_of_neg_of_pos hD (neg_pos.2 (F.neg 6 6 (by decide)))
    exact neg_of_mul_neg_right h' h5.le
  have hA : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2) := by
    rcases hA0 with h | h
    · exact Or.inl (k0p2_lexLt_of_w F 0 2 (by rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_left]; linarith))
    · exact Or.inr (k0p2_lexLt_of_w F 3 2 (by rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith))
  have hB : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3) := by
    rcases hB0 with h | h
    · exact Or.inl (k0p2_lexLt_of_w F 4 0 h)
    · exact Or.inr (k0p2_lexLt_of_w F 4 3 h)
  exact lexAny_of_v4603_2a_view F f0 f2 f6 hA hB

/-- Pure Radon step. -/
theorem k0p2_radon_real (s t p q r u : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (h : (s + t - 1) * p + q = s * r + t * u) (hlt : r < u) :
    (p < u ∨ q < u) ∧ (r < p ∨ r < q) := by
  constructor <;> by_contra hc <;> push_neg at hc <;>
    nlinarith [hc.1, hc.2, mul_pos hs ht, mul_le_mul_of_nonneg_left hc.1 hs.le,
      mul_le_mul_of_nonneg_left hc.2 ht.le]

/-- Radon relation of `hdec`, dotted with `e`. -/
theorem k0p2_radon_e (x : Fin 7 → ℝ³) (s t : ℝ)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (e : ℝ³) :
    (s + t - 1) * ⟪x 0, e⟫ + ⟪x 3, e⟫ = s * ⟪x 4, e⟫ + t * ⟪x 5, e⟫ := by
  have hR : x 3 + (s + t - 1) • x 0 = s • x 4 + t • x 5 := by
    linear_combination (norm := module) hdec
  have h := congrArg (fun v => ⟪v, e⟫) hR
  simp only [inner_add_left, real_inner_smul_left] at h
  linarith

theorem k0p2_e_eq (x : Fin 7 → ℝ³) :
    ⟪x 5, x 5 - x 4⟫ - ⟪x 4, x 5 - x 4⟫ = ‖x 5 - x 4‖ ^ 2 := by
  rw [← inner_sub_left, real_inner_self_eq_norm_sq]

/-- `L = ‖x5 - x4‖^2 > 0` from `0 < ⟪x6 - x4, x5 - x4⟫`. -/
theorem k0p2_L_pos (x : Fin 7 → ℝ³) (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) :
    0 < ‖x 5 - x 4‖ ^ 2 := by
  have hne : x 5 - x 4 ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hth6
    exact lt_irrefl _ hth6
  exact pow_pos (norm_pos_iff.2 hne) 2

theorem k0p2_e_lt (x : Fin 7 → ℝ³) (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) :
    ⟪x 4, x 5 - x 4⟫ < ⟪x 5, x 5 - x 4⟫ := by
  linarith [k0p2_e_eq x, k0p2_L_pos x hth6]

theorem k0p2_b_form (x : Fin 7 → ℝ³) (u : Fin 7) :
    ⟪x 5 - x 4, x u - x 4⟫ = ⟪x u, x 5 - x 4⟫ - ⟪x 4, x 5 - x 4⟫ := by
  rw [real_inner_comm (x u - x 4) (x 5 - x 4), inner_sub_left]

theorem k0p2_diff_comm (x : Fin 7 → ℝ³) (u : Fin 7) :
    ⟪x u - x 2, x 6 - x 4⟫ = ⟪x 6 - x 4, x u - x 4⟫ - ⟪x 6 - x 4, x 2 - x 4⟫ := by
  rw [show x u - x 2 = (x u - x 4) - (x 2 - x 4) by abel, inner_sub_left,
    ← real_inner_comm (x u - x 4) (x 6 - x 4), ← real_inner_comm (x 2 - x 4) (x 6 - x 4)]

/-- Vector identity `L ⟨N,N⟩ w = ⟨w,e⟩⟨N,N⟩ e + L f3(x6) N` dotted with `v`. -/
theorem k0p2_decomp_inner (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0) (v : ℝ³) :
    ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, v⟫ =
      ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫ * ⟪x 5 - x 4, v⟫
        + ‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6) * ⟪F.N 3, v⟫ := by
  have h := congrArg (fun y => ⟪y, v⟫) (k0_decomp62 F hkJ h4 h5)
  simp only [inner_add_left, real_inner_smul_left] at h
  linarith

theorem k0p2_facet3_zero (F : S0xFac 9 s0x_S24 x) (u : Fin 7) (hu : u = 0 ∨ u = 3) :
    ⟪F.N 3, x u - x 4⟫ = 0 := by
  rcases hu with rfl | rfl <;> rw [← F.hN, F.zero 3 _ (by decide), F.zero 3 4 (by decide), sub_zero]

theorem k0p2_facet3_two_eq (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 2 - x 4⟫ = F.f 3 (x 2) := by
  rw [← F.hN, F.zero 3 4 (by decide), sub_zero]

theorem k0p2_facet3_two_neg (F : S0xFac 9 s0x_S24 x) : F.f 3 (x 2) < 0 :=
  F.neg 3 2 (by decide)

theorem k0p2_facet3_six_neg (F : S0xFac 9 s0x_S24 x) : F.f 3 (x 6) < 0 :=
  F.neg 3 6 (by decide)

theorem k0p2_NN_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, F.N 3⟫ :=
  real_inner_self_pos.2 (fun h => by
    have := k0p2_facet3_two_neg F
    rw [← k0p2_facet3_two_eq F, h, inner_zero_left] at this
    exact lt_irrefl _ this)

theorem k0p2_pos_a (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (u : Fin 7) (hu : u = 0 ∨ u = 3)
    (hb : 0 < ⟪x 5 - x 4, x u - x 4⟫) : 0 < ⟪x 6 - x 4, x u - x 4⟫ := by
  have h := k0p2_decomp_inner F hkJ h4 h5 (x u - x 4)
  rw [k0p2_facet3_zero F u hu, mul_zero, add_zero] at h
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hL hNN).le, mul_pos (mul_pos hth6 hNN) hb]

theorem k0p2_a_lt_c (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (u : Fin 7) (hu : u = 0 ∨ u = 3)
    (hb : ⟪x 5 - x 4, x u - x 4⟫ < ‖x 5 - x 4‖ ^ 2) :
    ⟪x 6 - x 4, x u - x 4⟫ < ⟪x 6 - x 4, x 5 - x 4⟫ := by
  have h := k0p2_decomp_inner F hkJ h4 h5 (x u - x 4)
  rw [k0p2_facet3_zero F u hu, mul_zero, add_zero] at h
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hL hNN).le,
    mul_lt_mul_of_pos_left hb (mul_pos hth6 hNN)]

theorem k0p2_c_lt_a2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) :
    ⟪x 6 - x 4, x 5 - x 4⟫ < ⟪x 6 - x 4, x 2 - x 4⟫ := by
  have hth2' : ‖x 5 - x 4‖ ^ 2 < ⟪x 5 - x 4, x 2 - x 4⟫ := by
    rw [real_inner_comm (x 2 - x 4) (x 5 - x 4)]; exact hth2
  have h := k0p2_decomp_inner F hkJ h4 h5 (x 2 - x 4)
  rw [k0p2_facet3_two_eq F] at h
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  have hf := mul_pos_of_neg_of_neg (k0p2_facet3_six_neg F) (k0p2_facet3_two_neg F)
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hL hNN).le,
    mul_lt_mul_of_pos_left hth2' (mul_pos hth6 hNN), mul_pos hL hf]

theorem k0p2_hA0_lem (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) :
    ⟪x 0 - x 2, x 6 - x 4⟫ < 0 ∨ ⟪x 3 - x 2, x 6 - x 4⟫ < 0 := by
  have hr := k0p2_radon_e x s t hdec (x 5 - x 4)
  have hp := (k0p2_radon_real s t _ _ _ _ hs ht hst hr (k0p2_e_lt x hth6)).1
  have hc := k0p2_c_lt_a2 F hkJ h4 h5 hth6 hth2
  rcases hp with h | h
  · left
    have ha := k0p2_a_lt_c F hkJ h4 h5 hth6 0 (Or.inl rfl)
      (by rw [k0p2_b_form]; linarith [k0p2_e_eq x])
    rw [k0p2_diff_comm]; linarith
  · right
    have ha := k0p2_a_lt_c F hkJ h4 h5 hth6 3 (Or.inr rfl)
      (by rw [k0p2_b_form]; linarith [k0p2_e_eq x])
    rw [k0p2_diff_comm]; linarith

theorem k0p2_hB0_lem (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) :
    0 < ⟪x 0 - x 4, x 6 - x 4⟫ ∨ 0 < ⟪x 3 - x 4, x 6 - x 4⟫ := by
  have hr := k0p2_radon_e x s t hdec (x 5 - x 4)
  have hp := (k0p2_radon_real s t _ _ _ _ hs ht hst hr (k0p2_e_lt x hth6)).2
  rcases hp with h | h
  · left
    rw [← real_inner_comm]
    exact k0p2_pos_a F hkJ h4 h5 hth6 0 (Or.inl rfl) (by rw [k0p2_b_form]; linarith)
  · right
    rw [← real_inner_comm]
    exact k0p2_pos_a F hkJ h4 h5 hth6 3 (Or.inr rfl) (by rw [k0p2_b_form]; linarith)

/-- **Main (letters derived)**: `lexAny_of_v4603_2a62` with `hA0`, `hB0` proved from Radon and decomposition. -/
theorem lexAny_of_v4603_2a62' (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0)
    (s t : ℝ) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hc4 : 1 < oblX6 x 4)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) : Gen.LexAny F :=
  lexAny_of_v4603_2a62 F hkJ hD hc4
    (k0p2_hA0_lem F hkJ h4 h5 s t hs ht hst hdec hth6 hth2)
    (k0p2_hB0_lem F hkJ h4 h5 s t hs ht hst hdec hth6)

end Minimality.T24.OSpec
