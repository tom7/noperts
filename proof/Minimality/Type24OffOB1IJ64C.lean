module

public import Minimality.Type24OffOB1IJ64B
public import Minimality.M4Sym24

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `J64LtD` letters are empty in the region (job IMPJ64C)

nopert229 notes/RESMAP-OFFOB1.md section IMPJ64C.  `J64LtD` (Type24OffOB1IJ64B.lean) left, on the `64` tie
(`x 6 - x 4 ⊥ e4, e5`), an obtuse letter (empty for `F` in the region, `j64LtD_obtuse_out`) and an acute letter
`a4 ≤ 1`, i.e. `a4 = 1` in the region; both for `F` and for the mirror `π24 F` (the `52` tie).

* **Acute edge** (`J64N4`, `lexAny_of_j64N4`): on the `64` tie with an acute angle `0 4 3`, `a4 = 1`, `a5 ≥ 1` and
  the region inequalities `a3 b5 - a5 b3 > 0`, `a4 b5 - a5 b4 > 0`, the view `(-N4, x 5 - x 6, x 3 - x 0)` is a lex
  cell.  On the tie `-N4` is a positive multiple of `dA = |e4|² e5 - ⟪e4, e5⟫ e4` (`j64_n4_prop`: both are `⊥ e4` and
  `⊥ x 6 - x 4`), so every facet sign is an identity in `dA`: `016` down (`b5 > b4`, `⟪e4, e5⟫ < |e4|²`), `126` down
  (`|e4|² (a5 - 1) f126(x 0)`, at `a5 = 1` level 2), `235` up (`s ⟪N6, dA⟫ = -f235(x 0) (s |e4|² + (t - 1) ⟪e4, e5⟫)`,
  `t < 1` from `a3 b5 - a5 b3 > 0`, `j64_t_lt_one_a41`), `236` up (`t ⟪N7, dA⟫ = (f236(x 4) - f236(x 0)) ⟪x 0 - x 4,
  x 3 - x 4⟫ - |e4|² f236(x 4)`), `346` up (the acute angle), `0345` edge-on and up at level 2, `025` with the sign of
  `⟪e4, e5⟫`, `012` either way (down when `⟪e4, e5⟫ < 0`).  Rim: `0 4 6` on `046` at the bottom (level 1), ordered
  `6 < 4 < 0` at level 2; rims `0 4 6 2 5` / `0 2 6 4` / `0 1 2 6 4`.
* **Mirror obtuse** (`j64LtD_sym_obtuse_out`): the obtuse letter of `π24 F` contradicts `a3 b5 - a5 b3 > 0`.

So without a lex cell the `64` tie (and the `52` tie) forces a right angle `0 4 3` (`0 5 3`): `j64_letters_empty`.
Residue `Q45ResWR25 = Q45ResWR18 ∧ J64Right F`, **`OpenSpecialR25`** (`openSpecialR25_iff_R18`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64C
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- **On the `64` tie, `-N4` is a positive multiple of `dA = |e4|² e5 - ⟪e4, e5⟫ e4`** (on every covector): both
are `⊥ e4` and `⊥ x 6 - x 4` (Gram), and `⟪e5, dA⟫ > 0 > ⟪e5, N4⟫`. -/
theorem j64_n4_prop (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℝ³, ⟪N, -F.N 4⟫ = κ * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪N, x 5 - x 0⟫ -
      ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪N, x 4 - x 0⟫) := by
  set u := x 4 - x 0 with hu
  set v := x 6 - x 4 with hv
  set e5 := x 5 - x 0 with he5
  set w : ℝ³ := ⟪u, u⟫ • e5 - ⟪u, e5⟫ • u with hw
  have iw : ∀ N : ℝ³, ⟪N, w⟫ = ⟪u, u⟫ * ⟪N, e5⟫ - ⟪u, e5⟫ * ⟪N, u⟫ := by
    intro N; rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hu0 : u ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have wu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, iw]; ring
  have wv : ⟪w, v⟫ = 0 := by
    rw [real_inner_comm, iw, h5, show ⟪v, u⟫ = 0 from h4]; ring
  have du : ⟪F.N 4, u⟫ = 0 := by rw [hu, F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have dv : ⟪F.N 4, v⟫ = 0 := by rw [hv, F.inner_sub 4 6 4, F.zero 4 6 (by decide), F.zero 4 4 (by decide)]; ring
  have n3u : ⟪F.N 3, u⟫ = 0 := by
    rw [hu, F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have n3v : ⟪F.N 3, v⟫ ≠ 0 := by
    rw [hv, F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hG := Q45.gram_pos u v (F.N 3) hu0 n3u n3v
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have gw : ∀ N : ℝ³, G * ⟪N, w⟫ = det3 u v w * det3 u v N := by
    intro N
    have g := Q45.gram_decomp u v w N
    rw [wu, wv] at g
    linarith [g]
  have gd : ∀ N : ℝ³, G * ⟪N, F.N 4⟫ = det3 u v (F.N 4) * det3 u v N := by
    intro N
    have g := Q45.gram_decomp u v (F.N 4) N
    rw [du, dv] at g
    linarith [g]
  have r4 : ⟪e5, F.N 4⟫ < 0 := by
    rw [real_inner_comm, he5, F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have h4v : ⟪F.N 4, e5⟫ ≠ 0 := by rw [real_inner_comm]; exact r4.ne
  have hG2 := Q45.gram_pos u e5 (F.N 4) hu0 du h4v
  have rw' : 0 < ⟪e5, w⟫ := by rw [iw, real_inner_comm u e5]; nlinarith
  refine ⟨-⟪e5, F.N 4⟫ / ⟪e5, w⟫, div_pos (by linarith) rw', fun N => ?_⟩
  have e1 := gw N; have e2 := gd e5; have e3 := gw e5; have e4 := gd N
  have key : G * G * (⟪N, w⟫ * ⟪e5, F.N 4⟫ - ⟪e5, w⟫ * ⟪N, F.N 4⟫) = 0 := by
    linear_combination (G * ⟪e5, F.N 4⟫) * e1 + (det3 u v w * det3 u v N) * e2 -
      (G * ⟪N, F.N 4⟫) * e3 - (det3 u v w * det3 u v e5) * e4
  have hX : ⟪N, w⟫ * ⟪e5, F.N 4⟫ - ⟪e5, w⟫ * ⟪N, F.N 4⟫ = 0 :=
    (mul_eq_zero.mp key).resolve_left (mul_ne_zero hG.ne' hG.ne')
  rw [← iw, inner_neg_right, div_mul_eq_mul_div, eq_div_iff rw'.ne']
  linarith

/-- **At `a4 = 1` the region forces `t < 1`**: `a3 b5 - a5 b3 = b5 (1 - t) - s a5 b4` (`a3 = 1 + t (a5 - 1)`,
`b3 = s b4 + t b5`), and `b4, b5 > 0` (`016`). -/
theorem j64_t_lt_one_a41 (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : 1 ≤ oblX0 x 5)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (hs : 0 < s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : t < 1 := by
  have ev5 : ∀ v : Fin 7, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    have e := M4.fac_eval F 5 v
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    rw [e]; ring
  have ev1 : ∀ v : Fin 7, F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := by
    intro v
    have e := M4.fac_eval F 1 v
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [e]; ring
  have P5 := F.neg 5 0 (by decide)
  have P1 := F.neg 1 2 (by decide)
  have o50 : oblX0 x 0 = 1 := by
    have := ev5 0; field_simp at this ⊢; nlinarith
  have o10 : oblX2 x 0 = 0 := by
    have := ev1 0; rw [F.zero 1 0 (by decide)] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · linarith
  have b4 : 0 < oblX2 x 4 := by have := F.neg 1 4 (by decide); rw [ev1 4] at this; nlinarith
  have b5 : 0 < oblX2 x 5 := by have := F.neg 1 5 (by decide); rw [ev1 5] at this; nlinarith
  have E3 : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    have h3 := congrArg (fun v => ⟪F.N 5, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 5 3 0, F.inner_sub 5 4 0, F.inner_sub 5 5 0, ev5 3, ev5 4, ev5 5, ev5 0, o50] at h3
    have : (oblX0 x 3 - 1 - (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))) * F.f 5 (x 0) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have B3 : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    have h3 := congrArg (fun v => ⟪F.N 1, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 1 3 0, F.inner_sub 1 4 0, F.inner_sub 1 5 0, ev1 3, ev1 4, ev1 5, ev1 0, o10] at h3
    have : (oblX2 x 3 - (s * oblX2 x 4 + t * oblX2 x 5)) * F.f 1 (x 2) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  rw [ha4] at E3
  have id : oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 =
      oblX2 x 5 * (1 - t) - s * oblX0 x 5 * oblX2 x 4 := by
    rw [B3, show oblX0 x 3 = 1 + t * (oblX0 x 5 - 1) by linarith]; ring
  rw [id] at b2
  by_contra hc; push Not at hc
  nlinarith [mul_pos (mul_pos hs (by linarith : (0 : ℝ) < oblX0 x 5)) b4,
    mul_nonneg b5.le (by linarith : (0 : ℝ) ≤ t - 1)]

def rimN4a : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def UN4a : Finset (Fin 9) := {3, 6, 7, 8}
def DnN4a : Finset (Fin 9) := {0, 1, 2, 4, 5}
def rimN4b : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def UN4b : Finset (Fin 9) := {2, 3, 6, 7, 8}
def DnN4b : Finset (Fin 9) := {0, 1, 4, 5}
def rimN4c : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 4]
def UN4c : Finset (Fin 9) := {0, 2, 3, 6, 7, 8}
def DnN4c : Finset (Fin 9) := {1, 4, 5}

set_option maxHeartbeats 1000000 in
/-- **The `-N4` view closes the acute `64` tie edge `a4 = 1`** (`J64N4`): on the `64` tie with an acute angle `0 4 3`,
`a4 = 1`, `a5 ≥ 1`, `a3 b5 - a5 b3 > 0` and `a4 b5 - a5 b4 > 0`, the view `(-N4, x 5 - x 6, x 3 - x 0)` is a lex
cell (facet signs through `j64_n4_prop`; rim `0 4 6` at the bottom, `6 < 4 < 0` at level 2). -/
theorem lexAny_of_j64N4 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hac : 0 < ⟪x 0 - x 4, x 3 - x 4⟫) (ha4 : oblX0 x 4 = 1)
    (ha5 : 1 ≤ oblX0 x 5) (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have ht1 := j64_t_lt_one_a41 F ha4 ha5 b2 hs0 hdec
  obtain ⟨κ, hκ, hN⟩ := j64_n4_prop F h4 h5
  set E := ⟪x 4 - x 0, x 4 - x 0⟫ with hE
  set c := ⟪x 4 - x 0, x 5 - x 0⟫ with hc
  have hE0 : 0 < E := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hacI : ⟪x 0 - x 4, x 3 - x 4⟫ = (1 - s) * E - t * c := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, j64_d34 hdec, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]; ring
  have hcE : c < E := by
    rw [hacI] at hac
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
  -- oblique coordinates (facets 126, 016, 012)
  have ev5 : ∀ v : Fin 7, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    have e := M4.fac_eval F 5 v
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    rw [e]; ring
  have ev1 : ∀ v : Fin 7, F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := by
    intro v
    have e := M4.fac_eval F 1 v
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [e]; ring
  have ev0 : ∀ v : Fin 7, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    have e := M4.fac_eval F 0 v
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
    rw [e]; ring
  have P5 := F.neg 5 0 (by decide)
  have P1 := F.neg 1 2 (by decide)
  have P0 := F.neg 0 6 (by decide)
  have b4p : 0 < oblX2 x 4 := by have := F.neg 1 4 (by decide); rw [ev1 4] at this; nlinarith
  have b5p : 0 < oblX2 x 5 := by have := F.neg 1 5 (by decide); rw [ev1 5] at this; nlinarith
  have c4p : 0 < oblX6 x 4 := by have := F.neg 0 4 (by decide); rw [ev0 4] at this; nlinarith
  have c5p : 0 < oblX6 x 5 := by have := F.neg 0 5 (by decide); rw [ev0 5] at this; nlinarith
  have b45 : oblX2 x 4 < oblX2 x 5 := by
    rw [ha4, one_mul] at b3; nlinarith
  -- level-1 facet values `⟪N t, dA⟫` (times `κ`: `⟪N t, -N4⟫`)
  have q1 : ⟪F.N 1, -F.N 4⟫ < 0 := by
    rw [hN, F.inner_sub 1 5 0, F.inner_sub 1 4 0, F.zero 1 0 (by decide), ev1 5, ev1 4]
    have : 0 < E * oblX2 x 5 - c * oblX2 x 4 := by
      rcases le_or_gt c 0 with h | h
      · nlinarith
      · nlinarith [mul_lt_mul_of_pos_left b45 hE0, mul_lt_mul_of_pos_right hcE b4p]
    nlinarith [mul_pos hκ (mul_pos this (by linarith : (0 : ℝ) < -F.f 1 (x 2)))]
  have q3 : ⟪F.N 3, -F.N 4⟫ = 0 := by
    rw [hN, F.inner_sub 3 5 0, F.inner_sub 3 4 0, F.zero 3 5 (by decide), F.zero 3 4 (by decide),
      F.zero 3 0 (by decide)]; ring
  have v5 : ⟪F.N 5, -F.N 4⟫ = κ * (E * ((oblX0 x 5 - 1) * F.f 5 (x 0))) := by
    rw [hN, F.inner_sub 5 5 0, F.inner_sub 5 4 0, ev5 5, ev5 4, ha4]; ring
  have l5 : LexPos3 (-⟪F.N 5, -F.N 4⟫) (-⟪F.N 5, x 5 - x 6⟫) (-⟪F.N 5, x 3 - x 0⟫) := by
    rcases ha5.lt_or_eq with h | h
    · left; rw [v5]
      nlinarith [mul_pos hκ (mul_pos hE0 (mul_pos (by linarith : (0 : ℝ) < oblX0 x 5 - 1) (by linarith :
        (0 : ℝ) < -F.f 5 (x 0))))]
    · right
      refine ⟨by rw [v5, ← h]; ring, Or.inl ?_⟩
      rw [F.inner_sub 5 5 6, F.zero 5 6 (by decide), ev5 5, ← h]; linarith
  have q6 : 0 < ⟪F.N 6, -F.N 4⟫ := by
    have k6 := k0_f6 F hdec
    have z := k0_z35 F hs0 ht0 ht1.le hst hdec hac
    have zid : ⟪x 5 - x 3, x 0 - x 4⟫ = s * E + (t - 1) * c := by
      rw [show x 5 - x 3 = (1 - t) • (x 5 - x 0) - s • (x 4 - x 0) by
          rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module,
        show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm (x 4 - x 0) (x 5 - x 0)]; ring
    rw [zid] at z
    have key : s * ⟪F.N 6, -F.N 4⟫ = κ * (-F.f 6 (x 0) * (s * E + (t - 1) * c)) := by
      rw [hN, F.inner_sub 6 5 0, F.inner_sub 6 4 0, F.zero 6 5 (by decide)]
      rw [F.inner_sub 6 0 4] at k6
      linear_combination (κ * c) * k6
    have : 0 < s * ⟪F.N 6, -F.N 4⟫ := by
      rw [key]; exact mul_pos hκ (mul_pos (by linarith [F.neg 6 0 (by decide)]) z)
    exact pos_of_mul_pos_right this hs0.le
  have q7 : 0 < ⟪F.N 7, -F.N 4⟫ := by
    have k7 := bs_f7 F hdec
    have h3 := congrArg (fun v => ⟪F.N 7, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h3
    rw [F.inner_sub 7 3 0, F.inner_sub 7 4 0, F.inner_sub 7 5 0, F.zero 7 3 (by decide)] at h3
    rw [F.inner_sub 7 0 4] at k7
    have hA : 0 < F.f 7 (x 4) - F.f 7 (x 0) := by
      have : 0 < s * (F.f 7 (x 4) - F.f 7 (x 0)) := by
        have e : s * (F.f 7 (x 4) - F.f 7 (x 0)) = (t - 1) * F.f 7 (x 0) - t * F.f 7 (x 5) := by linarith
        have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith [F.neg 7 0 (by decide)] :
          (0 : ℝ) ≤ -F.f 7 (x 0))
        have m2 := mul_pos ht0 (by linarith [F.neg 7 5 (by decide)] : (0 : ℝ) < -F.f 7 (x 5))
        rw [e]; linarith
      exact pos_of_mul_pos_right this hs0.le
    have key : t * ⟪F.N 7, -F.N 4⟫ =
        κ * ((F.f 7 (x 4) - F.f 7 (x 0)) * ((1 - s) * E - t * c) - E * F.f 7 (x 4)) := by
      rw [hN, F.inner_sub 7 5 0, F.inner_sub 7 4 0]
      linear_combination (-(κ * E)) * h3
    have : 0 < t * ⟪F.N 7, -F.N 4⟫ := by
      rw [key, ← hacI]
      have m1 := mul_pos hA hac
      have m2 := mul_pos hE0 (by linarith [F.neg 7 4 (by decide)] : (0 : ℝ) < -F.f 7 (x 4))
      exact mul_pos hκ (by linarith)
    exact pos_of_mul_pos_right this ht0.le
  have q8 : 0 < ⟪F.N 8, -F.N 4⟫ := by
    have k := j64_f8_05 F hdec
    have key : t * ⟪F.N 8, -F.N 4⟫ = κ * (-F.f 8 (x 0) * ((1 - s) * E - t * c)) := by
      rw [hN, F.inner_sub 8 5 0, F.inner_sub 8 4 0, F.zero 8 4 (by decide)]
      linear_combination (-κ * E) * k
    have : 0 < t * ⟪F.N 8, -F.N 4⟫ := by
      rw [key, ← hacI]; exact mul_pos hκ (mul_pos (by linarith [F.neg 8 0 (by decide)]) hac)
    exact pos_of_mul_pos_right this ht0.le
  have v2 : ⟪F.N 2, -F.N 4⟫ = κ * (-c * F.f 2 (x 4)) := by
    rw [hN, F.inner_sub 2 5 0, F.inner_sub 2 4 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  -- the rim at level 2 (`x 5 - x 6`): `6 < 4 < 0`
  have r64 : ⟪x 6, x 5 - x 6⟫ < ⟪x 4, x 5 - x 6⟫ := by
    have hv : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
    have e : ⟪x 4 - x 6, x 5 - x 6⟫ = ⟪x 4 - x 6, x 4 - x 6⟫ - (⟪x 6 - x 4, x 5 - x 0⟫ - ⟪x 6 - x 4, x 4 - x 0⟫) := by
      rw [← inner_sub_right, show x 5 - x 6 = (x 4 - x 6) + (x 5 - x 4) by abel, inner_add_right,
        show x 5 - x 0 - (x 4 - x 0) = x 5 - x 4 by abel, show x 4 - x 6 = -(x 6 - x 4) by abel,
        inner_neg_left, inner_neg_left]; ring
    rw [h4, h5, inner_sub_left] at e; linarith
  have r40 : ⟪x 4, x 5 - x 6⟫ < ⟪x 0, x 5 - x 6⟫ := by
    have e : ⟪x 0 - x 4, x 5 - x 6⟫ = E - c + ⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [hE, hc, show x 0 - x 4 = -(x 4 - x 0) by abel,
        show x 5 - x 6 = (x 5 - x 0) - (x 4 - x 0) - (x 6 - x 4) by abel, inner_neg_left, inner_sub_right,
        inner_sub_right, real_inner_comm (x 6 - x 4) (x 4 - x 0)]; ring
    rw [h4, inner_sub_left] at e; linarith
  rcases lt_or_ge c 0 with hcn | hcn
  · -- `⟪e4, e5⟫ < 0`: `025` and `012` down, rim `0 4 6 2 5`
    have q2 : ⟪F.N 2, -F.N 4⟫ < 0 := by
      rw [v2]; exact mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg (by linarith) (F.neg 2 4 (by decide)))
    have q0 : ⟪F.N 0, -F.N 4⟫ < 0 := by
      have key : ⟪F.N 0, -F.N 4⟫ = κ * ((E * oblX6 x 5 - c * oblX6 x 4) * F.f 0 (x 6)) := by
        rw [hN, F.inner_sub 0 5 0, F.inner_sub 0 4 0, ev0 5, ev0 4, F.zero 0 0 (by decide)]; ring
      have m1 := mul_pos hE0 c5p
      have m2 := mul_pos (by linarith : (0 : ℝ) < -c) c4p
      have : 0 < E * oblX6 x 5 - c * oblX6 x 4 := by rw [neg_mul] at m2; linarith
      rw [key]; exact mul_neg_of_pos_of_neg hκ (mul_neg_of_pos_of_neg this P0)
    exact lexAny_of_view F ![.nrm 4 false, .pair 5 6, .pair 3 0] ![0, 0, 0] rimN4a UN4a DnN4a
      [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .zero), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos)]
      ⟨q0, q1, q2, q3, q6, q7, q8⟩ [[(6, 4, 1, .neg)], [(4, 0, 1, .neg)]] ⟨r64, r40⟩
      [(5, false)] l5 [] trivial (by decide)
  · -- `⟪e4, e5⟫ ≥ 0`: `025` up (level 1 or 2), `012` either way
    have l2 : LexPos3 ⟪F.N 2, -F.N 4⟫ ⟪F.N 2, x 5 - x 6⟫ ⟪F.N 2, x 3 - x 0⟫ := by
      rcases hcn.lt_or_eq with h | h
      · left; rw [v2]
        exact mul_pos hκ (by nlinarith [F.neg 2 4 (by decide)])
      · right
        refine ⟨by rw [v2, ← h]; ring, Or.inl ?_⟩
        rw [F.inner_sub 2 5 6, F.zero 2 5 (by decide)]; linarith [F.neg 2 6 (by decide)]
    have c0 : 0 < -⟪F.N 0, x 3 - x 0⟫ := by
      rw [F.inner_sub 0 3 0, F.zero 0 0 (by decide)]; linarith [F.neg 0 3 (by decide)]
    rcases lexPos3_or_neg (a := -⟪F.N 0, -F.N 4⟫) (b := -⟪F.N 0, x 5 - x 6⟫) c0 with l0 | l0
    · exact lexAny_of_view F ![.nrm 4 false, .pair 5 6, .pair 3 0] ![0, 0, 0] rimN4b UN4b DnN4b
        [(1, 0, .neg), (3, 0, .zero), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos)]
        ⟨q1, q3, q6, q7, q8⟩ [[(6, 4, 1, .neg)], [(4, 0, 1, .neg)]] ⟨r64, r40⟩
        [(0, false), (2, true), (5, false)] ⟨l0, l2, l5⟩ [] trivial (by decide)
    · simp only [neg_neg] at l0
      exact lexAny_of_view F ![.nrm 4 false, .pair 5 6, .pair 3 0] ![0, 0, 0] rimN4c UN4c DnN4c
        [(1, 0, .neg), (3, 0, .zero), (6, 0, .pos), (7, 0, .pos), (8, 0, .pos)]
        ⟨q1, q3, q6, q7, q8⟩ [[(6, 4, 1, .neg)], [(4, 0, 1, .neg)]] ⟨r64, r40⟩
        [(0, true), (2, true), (5, false)] ⟨l0, l2, l5⟩ [] trivial (by decide)

end IJ64C

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64CRes
open Minimality.LexCell

/-- **In the region the obtuse `J64LtD` letter of the mirror `π24 F` is empty** (the `52` tie, `x 2 - x 5 ⊥ e4, e5`):
`j64LtD_obtuse_out` for `π24 F`, whose off-wall inequality is the region's `a3 b5 - a5 b3 > 0`. -/
theorem j64LtD_sym_obtuse_out {F : S0xFac 9 s0x_S24 x} (hD : J64LtD (Sym.sym24 F))
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (h4 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0)
    (h5 : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) : 0 ≤ ⟪x 0 - x 5, x 3 - x 5⟫ := by
  have b1 : oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 3 -
      oblX0 (x ∘ Sym.pi24) 3 * oblX6 (x ∘ Sym.pi24) 4 < 0 := by
    simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]; linarith
  have h := j64LtD_obtuse_out hD b1
    (by simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_6]; exact h4)
    (by simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_5, Sym.pi24_4, Sym.pi24_6]; exact h5)
  simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] at h
  exact h

/-- **Without a lex cell the `64` tie forces a right angle `0 4 3` in the region** (`j64LtD_obtuse_out`,
`lexAny_of_j64N4`): obtuse contradicts `a4 c3 - a3 c4 < 0`; acute gives `a4 = 1` and the `-N4` view. -/
theorem j64_tie_right (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h4a : 1 ≤ oblX0 x 4)
    (h5a : 1 ≤ oblX0 x 5) (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := by
  have hD := j64LtD_of F hL
  rcases (j64LtD_obtuse_out hD b1 h4 h5).lt_or_eq with hac | h
  · exact absurd (lexAny_of_j64N4 F h4 h5 hac (le_antisymm ((hD h4 h5).2 hac) h4a) h5a b2 b3) hL
  · exact h.symm

/-- **The mirror: without a lex cell the `52` tie forces a right angle `0 5 3` in the region** (`j64_tie_right` for
`π24 F`; the region inequalities map to each other). -/
theorem j64_tie_right_sym (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h4a : 1 ≤ oblX0 x 4)
    (h5a : 1 ≤ oblX0 x 5) (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (h4 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0)
    (h5 : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) : ⟪x 0 - x 5, x 3 - x 5⟫ = 0 := by
  have h := j64_tie_right (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h))
    (by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]; exact h5a) (by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]; exact h4a)
    (by simp only [Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_3, Sym.pi24_4]; linarith)
    (by simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_3, Sym.pi24_5]; linarith)
    (by simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_4, Sym.pi24_5]; linarith)
    (by simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_6]; exact h4)
    (by simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_5, Sym.pi24_4, Sym.pi24_6]; exact h5)
  simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] at h
  exact h

/-- On the `64` tie the angle `0 4 3` is right, on the `52` tie the angle `0 5 3` (what is left of `J64LtD F` and
`J64LtD (π24 F)` in the region). -/
def J64Right {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0) ∧
    (⟪x 2 - x 5, x 5 - x 0⟫ = 0 → ⟪x 2 - x 5, x 4 - x 0⟫ = 0 → ⟪x 0 - x 5, x 3 - x 5⟫ = 0)

/-- **The `J64` letters are empty in the region** (both sides): without a lex cell, at a point of the region, the
`64` tie and the `52` tie only occur with a right angle `0 4 3` resp. `0 5 3`, so neither strict clause of `J64LtD F`
nor of `J64LtD (π24 F)` (obtuse / acute) is ever met. -/
theorem j64_letters_empty (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h4a : 1 ≤ oblX0 x 4)
    (h5a : 1 ≤ oblX0 x 5) (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) : J64Right F :=
  ⟨j64_tie_right F hL h4a h5a b1 b2 b3, j64_tie_right_sym F hL h4a h5a b1 b2 b4⟩

/-- `Q45ResWR18` with the `64` / `52` tie letters reduced to the right angle (`J64Right`). -/
def Q45ResWR25 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR18 F ∧ J64Right F

/-- **On the hole in the region, `Q45ResWR18 ⊆ Q45ResWR25`** (`j64_letters_empty`). -/
theorem q45ResWR25_of_R18 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR18 F) (hF : HoleFull x F)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) : Q45ResWR25 F :=
  ⟨hr, j64_letters_empty F hF.1.2.2.2.1 h4a h5a b1 b2 b3 b4⟩

/-- [OPEN] **The special piece with the `64` / `52` tie letters reduced to the right angle, Rupert form**:
`OpenSpecialR18` with `Q45ResWR25` in place of `Q45ResWR18` (equivalent to it: `openSpecialR25_iff_R18`). -/
def OpenSpecialR25 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR25 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR25 ↔ OpenSpecialR18` (`q45ResWR25_of_R18`; the other direction is
`Q45ResWR25 ⊆ Q45ResWR18`). -/
theorem openSpecialR25_iff_R18 : OpenSpecialR25 ↔ OpenSpecialR18 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR25_of_R18 hr hF h4 h5 b1 b2 b3 b4) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR25 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R25 (h : OpenSpecialR25) : OpenSpecialQU :=
  openSpecialQU_of_R18 (openSpecialR25_iff_R18.1 h)

/-- [PROVED] Generic + special (`64` / `52` tie letters reduced to the right angle) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R25 (h1 : OpenOB1) (h2 : OpenSpecialR25) : Open24Rupert :=
  open24Rupert_of_split_R18 h1 (openSpecialR25_iff_R18.1 h2)

end IJ64CRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR25` (IMPJ64C). -/
theorem open24Rupert_of_cellCoverEmpty28_R25 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR25) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R18 hN (OSpec.openSpecialR25_iff_R18.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR25`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R25 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR25) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R18 hN (OSpec.openSpecialR25_iff_R18.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR25`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R25 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR25) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R18 hN (OSpec.openSpecialR25_iff_R18.1 hS)

end Minimality.T24.Cell
