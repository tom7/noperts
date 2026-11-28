module

public import Minimality.Type24OffOB1IJ64F

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `5`-valley of the right-angle `64` tie off the double wall (job J64CARBON)

nopert229 notes/RESMAP-OFFOB1.md section J64CARBON (refereed from Carbon A97 Part 2, Theorem 2.4).

On the `64` tie with the right angle `0 4 3` the vectors `x 0 - x 4`, `x 3 - x 4`, `x 6 - x 4` are pairwise
perpendicular (a cube corner at `x 4`).  Off the double wall (`a4 > 1` or `a5 > 1`) the edge direction
`u0 = x 0 - x 3` of the quadrilateral `0345` is a level 1 with **every facet but `0345` strict**
(`012 016 025 046 126` up, `235 236 346` down; `126` by `j64g_f5`), and in the `5`-valley (`5` at or below `2`
and `3` along `e5`) the depths along `u0` satisfy `3 < 5 < 0` and `4 = 6` (`j64g_350`, `j64g_46`).  The position
of `2` among `4 = 6` and `5` along `u0` picks the view:
* `6 < 2 < 5`: `(u0, -N3, x 0 - x 5)`, rim `0 5 2 6 4` (**`J64G1`**);
* `5 < 2 < 6`: `(u0, N3, x 5 - x 0)`, rim `3 4 6 2 5` (**`J64G2`**);
* `5 < 2`: level 1 `w25 = α (x 0 - x 5) + β (x 0 - x 3)` (`α = ⟪x 2 - x 5, u0⟫`, `β = ⟪x 2 - x 5, e5⟫`, so
  `2 ~ 5` at level 1), split on `5` vs `4` along `w25` (**`J64G3a`** / **`J64G3b`**);
* `2 < 5` and `2 < 6`: level 1 `w24 = p (x 0 - x 3) + q (x 0 - x 4)` (`p = ⟪x 2 - x 4, x 0 - x 4⟫ > 0` by the
  cube corner, `q = -⟪x 2 - x 4, u0⟫`, so `2 ~ 4 ~ 6` at level 1); `s w24 = q t (x 5 - x 3) + μ (x 0 - x 3)`
  (`j64g_w24dec`), so `⟪N235, w24⟫ ≤ 0` puts `w24` in the cone of `x 5 - x 3`, `x 0 - x 3` (`236` down, `3 < 5 < 0`);
  views **`J64G4a1`**, **`J64G4a2`**, and for `⟪N235, w24⟫ > 0` **`J64G4b`** (`236` down) or a **facet cell**
  of `346` (`236` up: `j64g_fc4b`).
The facets `236`, `346` along `x 0 - x 5` are down for `c > 0` only (`j64e5_quad`); for `c ≤ 0` the `w25` views
keep them as hypotheses.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64G
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- The `5 < 2` level: `⟪x 2 - x 5, w25⟫ = 0`, in the cone of `x 0 - x 5`, `x 0 - x 3`. -/
noncomputable def w25 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 2 - x 5, x 0 - x 3⟫ • (x 0 - x 5) + ⟪x 2 - x 5, x 5 - x 0⟫ • (x 0 - x 3)

/-- The long-tail level: `⟪x 2 - x 4, w24⟫ = 0`, in the cone of `x 0 - x 3`, `x 0 - x 4`. -/
noncomputable def w24 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 2 - x 4, x 0 - x 4⟫ • (x 0 - x 3) + ⟪x 2 - x 4, x 3 - x 0⟫ • (x 0 - x 4)

theorem j64g_iw25 (N : ℝ³) : ⟪N, w25 x⟫ =
    ⟪x 2 - x 5, x 0 - x 3⟫ * ⟪N, x 0 - x 5⟫ + ⟪x 2 - x 5, x 5 - x 0⟫ * ⟪N, x 0 - x 3⟫ := by
  rw [w25, inner_add_right, real_inner_smul_right, real_inner_smul_right]

theorem j64g_iw24 (N : ℝ³) : ⟪N, w24 x⟫ =
    ⟪x 2 - x 4, x 0 - x 4⟫ * ⟪N, x 0 - x 3⟫ + ⟪x 2 - x 4, x 3 - x 0⟫ * ⟪N, x 0 - x 4⟫ := by
  rw [w24, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- Membership signs of `⟪N t, x a - x b⟫`. -/
theorem j64g_up (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b : Fin 7} (ha : a ∈ s0x_S24 t) (hb : b ∉ s0x_S24 t) :
    0 < ⟪F.N t, x a - x b⟫ := by
  rw [F.inner_sub, F.zero t a ha]; linarith [F.neg t b hb]

theorem j64g_dn (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b : Fin 7} (ha : a ∉ s0x_S24 t) (hb : b ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ < 0 := by
  rw [F.inner_sub, F.zero t b hb]; linarith [F.neg t a ha]

theorem j64g_z (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b : Fin 7} (ha : a ∈ s0x_S24 t) (hb : b ∈ s0x_S24 t) :
    ⟪F.N t, x a - x b⟫ = 0 := by
  rw [F.inner_sub, F.zero t a ha, F.zero t b hb]; ring

/-- **`126` is up along `u0 = x 0 - x 3` off the double wall**: `⟪N126, x 3 - x 0⟫ =
(s (a4 - 1) + t (a5 - 1)) f126(x 0)` (`j64e5_ev5`). -/
theorem j64g_f5 (F : S0xFac 9 s0x_S24 x) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) : 0 < ⟪F.N 5, x 0 - x 3⟫ := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have e : ⟪F.N 5, x 0 - x 3⟫ = -(s * ⟪F.N 5, x 4 - x 0⟫ + t * ⟪F.N 5, x 5 - x 0⟫) := by
    rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_right, hdec, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have v4 : ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub 5 4 0, j64e5_ev5 F 4]; ring
  have v5 : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub 5 5 0, j64e5_ev5 F 5]; ring
  have P := F.neg 5 0 (by decide)
  rw [e, v4, v5]
  rcases hw with h | h
  · nlinarith [mul_pos (mul_pos hs0 (by linarith : (0 : ℝ) < oblX0 x 4 - 1)) (by linarith : (0 : ℝ) < -F.f 5 (x 0)),
      mul_nonneg (mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ oblX0 x 5 - 1)) (by linarith : (0 : ℝ) ≤ -F.f 5 (x 0))]
  · nlinarith [mul_pos (mul_pos ht0 (by linarith : (0 : ℝ) < oblX0 x 5 - 1)) (by linarith : (0 : ℝ) < -F.f 5 (x 0)),
      mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ oblX0 x 4 - 1)) (by linarith : (0 : ℝ) ≤ -F.f 5 (x 0))]

/-- `x 6 - x 4 ⊥ x 0 - x 3` on the `64` tie (`x 3 - x 0 = s e4 + t e5`). -/
theorem j64g_63 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ⟪x 6 - x 4, x 0 - x 3⟫ = 0 := by
  obtain ⟨s, t, _hs0, _ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_right, hdec, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, h4, h5]; ring

/-- Depth form of `j64g_63`: `4 ~ 6` along `w` whenever `x 6 - x 4 ⊥ w`. -/
theorem j64g_46 {w : ℝ³} (h : ⟪x 6 - x 4, w⟫ = 0) : ⟪x 4, w⟫ = ⟪x 6, w⟫ := by
  rw [inner_sub_left] at h; linarith

/-- **`3 < 5 < 0` along `u0` in the `5`-valley** (`5` at or below `3` along `e5`):
`⟪x 0 - x 5, u0⟫ = |e5|² + ⟪x 3 - x 5, e5⟫`, `⟪x 5 - x 3, u0⟫ = |x 5 - x 3|² + ⟪x 3 - x 5, e5⟫`. -/
theorem j64g_350 (F : S0xFac 9 s0x_S24 x) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) :
    ⟪x 3, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 5, x 0 - x 3⟫ < ⟪x 0, x 0 - x 3⟫ := by
  have p5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have p53 : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have a1 : ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ = ⟪x 5 - x 3, x 5 - x 3⟫ + (⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have a2 : ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ + (⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  constructor <;> linarith

/-- **The cube corner at `x 4`**: `346` is `⊥ x 3 - x 4, x 6 - x 4`, as is `x 0 - x 4`, so
`⟪x 0 - x 4, w⟫ f346(x 0) = |x 0 - x 4|² ⟪N346, w⟫` (Gram in the plane `346`). -/
theorem j64g_c8 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (w : ℝ³) :
    ⟪x 0 - x 4, w⟫ * F.f 8 (x 0) = ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪F.N 8, w⟫ := by
  have av : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm, show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, h4, neg_zero]
  set u := x 3 - x 4 with hu
  set v := x 6 - x 4 with hv
  set a := x 0 - x 4 with ha
  have hu0 : u ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have n3u : ⟪F.N 3, u⟫ = 0 := j64g_z F (by decide) (by decide)
  have n3v : ⟪F.N 3, v⟫ ≠ 0 := (j64g_dn F (by decide) (by decide)).ne
  have hG := Q45.gram_pos u v (F.N 3) hu0 n3u n3v
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have au : ⟪a, u⟫ = 0 := hra
  have n8u : ⟪F.N 8, u⟫ = 0 := j64g_z F (by decide) (by decide)
  have n8v : ⟪F.N 8, v⟫ = 0 := j64g_z F (by decide) (by decide)
  have n8a : ⟪F.N 8, a⟫ = F.f 8 (x 0) := by rw [ha, F.inner_sub, F.zero 8 4 (by decide)]; ring
  have g1 : G * ⟪a, w⟫ = det3 u v a * det3 u v w := by
    have g := Q45.gram_decomp u v a w; rw [au, av, real_inner_comm a w] at g; linear_combination g
  have g2 : G * ⟪F.N 8, a⟫ = det3 u v a * det3 u v (F.N 8) := by
    have g := Q45.gram_decomp u v a (F.N 8); rw [au, av] at g; linear_combination g
  have g3 : G * ⟪a, a⟫ = det3 u v a * det3 u v a := by
    have g := Q45.gram_decomp u v a a; rw [au, av] at g; linear_combination g
  have g4 : G * ⟪F.N 8, w⟫ = det3 u v w * det3 u v (F.N 8) := by
    have g := Q45.gram_decomp u v w (F.N 8); rw [n8u, n8v] at g; linear_combination g
  have key : G * G * (⟪a, w⟫ * ⟪F.N 8, a⟫ - ⟪a, a⟫ * ⟪F.N 8, w⟫) = 0 := by
    linear_combination (G * ⟪F.N 8, a⟫) * g1 + (det3 u v a * det3 u v w) * g2 -
      (G * ⟪F.N 8, w⟫) * g3 - (det3 u v a * det3 u v a) * g4
  have hX := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hG.ne' hG.ne')
  rw [← n8a]; linarith

/-- **`p = ⟪x 2 - x 4, x 0 - x 4⟫ > 0`** (`j64g_c8` at `w = x 2 - x 4`: `f346(x 2), f346(x 0) < 0`). -/
theorem j64g_p (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) : 0 < ⟪x 2 - x 4, x 0 - x 4⟫ := by
  have e := j64g_c8 F h4 hra (x 2 - x 4)
  have n82 : ⟪F.N 8, x 2 - x 4⟫ = F.f 8 (x 2) := by rw [F.inner_sub, F.zero 8 4 (by decide)]; ring
  rw [n82, real_inner_comm] at e
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have P0 := F.neg 8 0 (by decide); have P2 := F.neg 8 2 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_pos hA (by linarith : (0 : ℝ) < -F.f 8 (x 2)), mul_nonneg (by linarith : (0 : ℝ) ≤ -⟪x 2 - x 4, x 0 - x 4⟫)
    (by linarith : (0 : ℝ) ≤ -F.f 8 (x 0))]

/-! ### The views along `u0` -/

def rimG1J : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def UG1J : Finset (Fin 9) := {0, 1, 2, 4, 5}
def DnG1J : Finset (Fin 9) := {3, 6, 7, 8}
def rimG2J : ZMod 5 → Fin 7 := ![3, 4, 6, 2, 5]
def UG2J : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
def DnG2J : Finset (Fin 9) := {6, 7, 8}

set_option maxHeartbeats 1000000 in
/-- **`J64G1`: `6 < 2 < 5` along `u0`**: the view `(x 0 - x 3, -N3, x 0 - x 5)` is a lex cell (rim `0 5 2 6 4`,
`4 ~ 6` broken by `-N3`, `5 < 0` by the valley). -/
theorem lexAny_of_j64G1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h62 : ⟪x 6, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫) (h25 : ⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫) : Gen.LexAny F := by
  exact lexAny_of_view F ![.pair 0 3, .nrm 3 false, .pair 0 5] 0 rimG1J UG1J DnG1J
    [(5, 0, .pos)] (j64g_f5 F ha4 ha5 hw)
    [[(4, 6, 0, .zero)], [(6, 2, 0, .neg)], [(2, 5, 0, .neg)], [(5, 0, 0, .neg)]]
    ⟨j64g_46 (j64g_63 F h4 h5), h62, h25, (j64g_350 F hv3).2⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`J64G2`: `5 < 2 < 6` along `u0`**: the view `(x 0 - x 3, N3, x 5 - x 0)` is a lex cell (rim `3 4 6 2 5`). -/
theorem lexAny_of_j64G2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h52 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫) (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫) : Gen.LexAny F := by
  exact lexAny_of_view F ![.pair 0 3, .nrm 3 true, .pair 5 0] 0 rimG2J UG2J DnG2J
    [(5, 0, .pos)] (j64g_f5 F ha4 ha5 hw)
    [[(4, 6, 0, .zero)], [(3, 5, 0, .neg)], [(5, 2, 0, .neg)], [(2, 6, 0, .neg)]]
    ⟨j64g_46 (j64g_63 F h4 h5), (j64g_350 F hv3).1, h52, h26⟩ [] trivial [] trivial (by decide)

/-! ### Lex helpers -/

theorem j64g_lex {a b c : ℝ} (h1 : 0 ≤ a) (h2 : a = 0 → 0 < b) : LexPos3 a b c := by
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl (h2 h.symm)⟩

theorem j64g_lexn {a b c : ℝ} (h1 : a ≤ 0) (h2 : a = 0 → b < 0) : LexPos3 (-a) (-b) (-c) :=
  j64g_lex (by linarith) (fun h => by have := h2 (by linarith); linarith)

/-- Not lex-down and not `(0, 0, _)` gives lex-up. -/
theorem j64g_lex_up {a b c : ℝ} (hz : ¬ (a = 0 ∧ b = 0)) (h : ¬ LexPos3 (-a) (-b) (-c)) : LexPos3 a b c := by
  unfold LexPos3 at h ⊢
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact absurd (Or.inl (by linarith)) h
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact absurd (Or.inr ⟨by linarith, Or.inl (by linarith)⟩) h
    · exact absurd ⟨ha, hb⟩ hz
    · exact Or.inr ⟨ha, Or.inl hb⟩
  · exact Or.inl ha

/-! ### The `w25` views (`5 < 2` along `u0`) -/

/-- Signs at `w25`: `⟪x 2 - x 5, w25⟫ = 0`, `⟪x 6 - x 4, w25⟫ = 0`, `0 < ⟪x 0 - x 5, w25⟫`, `3 ≤ 5`. -/
theorem j64g_w25 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h52 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫) :
    ⟪x 2 - x 5, w25 x⟫ = 0 ∧ ⟪x 6 - x 4, w25 x⟫ = 0 ∧ 0 < ⟪x 0 - x 5, w25 x⟫ ∧
      0 ≤ ⟪x 5 - x 3, w25 x⟫ := by
  have hal : 0 < ⟪x 2 - x 5, x 0 - x 3⟫ := by rw [inner_sub_left]; linarith
  have hbe : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
  have e05 : x 0 - x 5 = -(x 5 - x 0) := by abel
  have p5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨d35, d50⟩ := j64g_350 F hv3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [j64g_iw25, e05, inner_neg_right]; ring
  · rw [j64g_iw25, e05, inner_neg_right, h5, j64g_63 F h4 h5]; ring
  · rw [j64g_iw25]
    have a1 : ⟪x 0 - x 5, x 0 - x 5⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by rw [e05, inner_neg_neg]
    have a2 : ⟪x 0 - x 5, x 0 - x 3⟫ = ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ := inner_sub_left _ _ _
    rw [real_inner_comm (x 0 - x 5) (x 0 - x 5)] at a1
    nlinarith [mul_pos hal p5, mul_nonneg hbe (by linarith : (0 : ℝ) ≤ ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫)]
  · rw [j64g_iw25]
    have a1 : ⟪x 5 - x 3, x 0 - x 5⟫ = ⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫ := by
      rw [e05, inner_neg_right, inner_sub_left]; ring
    have a2 : ⟪x 5 - x 3, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ := inner_sub_left _ _ _
    rw [a1, a2]
    nlinarith [mul_nonneg hal.le (by linarith : (0 : ℝ) ≤ ⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫),
      mul_nonneg hbe (by linarith : (0 : ℝ) ≤ ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫)]

/-- Facet signs at `w25` from membership (`012 016 046` up, `235` down, `0345` edge-on, `025` and `126` at least
edge-on, strictly up when `β > 0`). -/
theorem j64g_f25 (F : S0xFac 9 s0x_S24 x) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h52 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫) :
    0 < ⟪F.N 0, w25 x⟫ ∧ 0 < ⟪F.N 1, w25 x⟫ ∧ 0 < ⟪F.N 4, w25 x⟫ ∧ ⟪F.N 3, w25 x⟫ = 0 ∧
      ⟪F.N 6, w25 x⟫ < 0 ∧ 0 ≤ ⟪F.N 2, w25 x⟫ ∧ 0 ≤ ⟪F.N 5, w25 x⟫ ∧
      (⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ → 0 < ⟪F.N 2, w25 x⟫ ∧ 0 < ⟪F.N 5, w25 x⟫) := by
  have hal : 0 < ⟪x 2 - x 5, x 0 - x 3⟫ := by rw [inner_sub_left]; linarith
  have hbe : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
  have f5 := j64g_f5 F ha4 ha5 hw
  have v5 : 0 ≤ ⟪F.N 5, x 0 - x 5⟫ := by
    rw [F.inner_sub 5 0 5, j64e5_ev5 F 5]; nlinarith [F.neg 5 0 (by decide)]
  have u2 : 0 < ⟪F.N 2, x 0 - x 3⟫ := j64g_up F (by decide) (by decide)
  have z2 : ⟪F.N 2, x 0 - x 5⟫ = 0 := j64g_z F (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hb => ⟨?_, ?_⟩⟩ <;> rw [j64g_iw25]
  · nlinarith [mul_pos hal (j64g_up F (t := 0) (a := 0) (b := 5) (by decide) (by decide)),
      mul_nonneg hbe (j64g_up F (t := 0) (a := 0) (b := 3) (by decide) (by decide)).le]
  · nlinarith [mul_pos hal (j64g_up F (t := 1) (a := 0) (b := 5) (by decide) (by decide)),
      mul_nonneg hbe (j64g_up F (t := 1) (a := 0) (b := 3) (by decide) (by decide)).le]
  · nlinarith [mul_pos hal (j64g_up F (t := 4) (a := 0) (b := 5) (by decide) (by decide)),
      mul_nonneg hbe (j64g_up F (t := 4) (a := 0) (b := 3) (by decide) (by decide)).le]
  · rw [j64g_z F (t := 3) (a := 0) (b := 5) (by decide) (by decide),
      j64g_z F (t := 3) (a := 0) (b := 3) (by decide) (by decide)]; ring
  · nlinarith [mul_pos hal (by linarith [j64g_dn F (t := 6) (a := 0) (b := 5) (by decide) (by decide)] :
      (0 : ℝ) < -⟪F.N 6, x 0 - x 5⟫),
      mul_nonneg hbe (by linarith [j64g_dn F (t := 6) (a := 0) (b := 3) (by decide) (by decide)] :
      (0 : ℝ) ≤ -⟪F.N 6, x 0 - x 3⟫)]
  · rw [z2]; nlinarith [mul_nonneg hbe u2.le]
  · nlinarith [mul_nonneg hal.le v5, mul_nonneg hbe f5.le]
  · have : 0 < ⟪x 2 - x 5, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
    rw [z2]; nlinarith [mul_pos this u2]
  · have : 0 < ⟪x 2 - x 5, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
    nlinarith [mul_nonneg hal.le v5, mul_pos this f5]

/-- **For `c > 0` the facets `236`, `346` are down along `w25`** (`j64e5_quad`: both down along `x 0 - x 5` when
`s < 1`, and along `u0` by membership). -/
theorem j64g_78 (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h52 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫) :
    ⟪F.N 7, w25 x⟫ < 0 ∧ ⟪F.N 8, w25 x⟫ < 0 := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).1 hc
  obtain ⟨k7, k8⟩ := j64e5_quad F hdec
  have hal : 0 < ⟪x 2 - x 5, x 0 - x 3⟫ := by rw [inner_sub_left]; linarith
  have hbe : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
  have e05 : x 0 - x 5 = -(x 5 - x 0) := by abel
  have q7 : ⟪F.N 7, x 0 - x 5⟫ < 0 := by
    have : 0 < t * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [k7]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 7 0 (by decide)] :
        (0 : ℝ) < -F.f 7 (x 0)), mul_pos hs0 (by linarith [F.neg 7 4 (by decide)] : (0 : ℝ) < -F.f 7 (x 4))]
    rw [e05, inner_neg_right]; linarith [pos_of_mul_pos_right this ht0.le]
  have q8 : ⟪F.N 8, x 0 - x 5⟫ < 0 := by
    have : 0 < t * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [k8]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 8 0 (by decide)] :
        (0 : ℝ) < -F.f 8 (x 0))]
    rw [e05, inner_neg_right]; linarith [pos_of_mul_pos_right this ht0.le]
  have d7 := j64g_dn F (t := 7) (a := 0) (b := 3) (by decide) (by decide)
  have d8 := j64g_dn F (t := 8) (a := 0) (b := 3) (by decide) (by decide)
  constructor <;> rw [j64g_iw25]
  · nlinarith [mul_pos hal (by linarith : (0 : ℝ) < -⟪F.N 7, x 0 - x 5⟫),
      mul_nonneg hbe (by linarith : (0 : ℝ) ≤ -⟪F.N 7, x 0 - x 3⟫)]
  · nlinarith [mul_pos hal (by linarith : (0 : ℝ) < -⟪F.N 8, x 0 - x 5⟫),
      mul_nonneg hbe (by linarith : (0 : ℝ) ≤ -⟪F.N 8, x 0 - x 3⟫)]

def rimG3B : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def UG3B : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
def DnG3B : Finset (Fin 9) := {6, 7}

set_option maxHeartbeats 2000000 in
/-- **`J64G3a`: `5 < 2` along `u0` and `5` below `4` along `w25`**: the view `(w25, x 0 - x 3, N3)` is a lex cell
when `236` is down along `w25` (rim `3 4 6 2 5` if `346` is down, `2 5 3 6` if it is up; `2 ~ 5` at level 1
broken by `u0`, `3 ≤ 5` at level 1 broken by `u0`). -/
theorem lexAny_of_j64G3a (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h52 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫)
    (h54 : ⟪x 5 - x 4, w25 x⟫ < 0) (h7 : ⟪F.N 7, w25 x⟫ < 0) : Gen.LexAny F := by
  obtain ⟨z25, z46, _p05, p35⟩ := j64g_w25 F h4 h5 hv3 hv2 h52
  obtain ⟨f0, f1, f4, f3, f6, f2, f5, _⟩ := j64g_f25 F ha4 ha5 hw hv2 h52
  obtain ⟨d35, _⟩ := j64g_350 F hv3
  have l2 : LexPos3 ⟪F.N 2, w25 x⟫ ⟪F.N 2, x 0 - x 3⟫ ⟪F.N 2, F.N 3⟫ :=
    j64g_lex f2 (fun _ => j64g_up F (by decide) (by decide))
  have l5 : LexPos3 ⟪F.N 5, w25 x⟫ ⟪F.N 5, x 0 - x 3⟫ ⟪F.N 5, F.N 3⟫ :=
    j64g_lex f5 (fun _ => j64g_f5 F ha4 ha5 hw)
  have r52 : ⟪x 5, w25 x⟫ = ⟪x 2, w25 x⟫ := by rw [inner_sub_left] at z25; linarith
  have r26 : ⟪x 2, w25 x⟫ < ⟪x 6, w25 x⟫ := by
    rw [inner_sub_left] at z46 h54; linarith
  have r35 : LexPos3 (⟪x 5, w25 x⟫ - ⟪x 3, w25 x⟫) (⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫)
      (⟪x 5, F.N 3⟫ - ⟪x 3, F.N 3⟫) :=
    j64g_lex (by rw [inner_sub_left] at p35; linarith) (fun _ => by linarith)
  rcases le_or_gt ⟪F.N 8, w25 x⟫ 0 with h8 | h8
  · have l8 : LexPos3 (-⟪F.N 8, w25 x⟫) (-⟪F.N 8, x 0 - x 3⟫) (-⟪F.N 8, F.N 3⟫) :=
      j64g_lexn h8 (fun _ => j64g_dn F (by decide) (by decide))
    exact lexAny_of_view F ![.free, .pair 0 3, .nrm 3 true] ![w25 x, 0, 0] rimG2J UG2J DnG2J
      [(0, 0, .pos), (1, 0, .pos), (4, 0, .pos), (3, 0, .zero), (6, 0, .neg), (7, 0, .neg)]
      ⟨f0, f1, f4, f3, f6, h7⟩
      [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(5, 2, 0, .zero)], [(5, 2, 1, .neg)], [(2, 6, 0, .neg)]]
      ⟨j64g_46 z46, j64g_46 (j64g_63 F h4 h5), r52, h52, r26⟩
      [(2, true), (5, true), (8, false)] ⟨l2, l5, l8⟩ [[(3, 5)]] r35 (by decide)
  · have l8 : LexPos3 ⟪F.N 8, w25 x⟫ ⟪F.N 8, x 0 - x 3⟫ ⟪F.N 8, F.N 3⟫ := Or.inl h8
    exact lexAny_of_view F ![.free, .pair 0 3, .nrm 3 true] ![w25 x, 0, 0] rimG3B UG3B DnG3B
      [(0, 0, .pos), (1, 0, .pos), (4, 0, .pos), (3, 0, .zero), (6, 0, .neg), (7, 0, .neg)]
      ⟨f0, f1, f4, f3, f6, h7⟩
      [[(5, 2, 0, .zero)], [(5, 2, 1, .neg)], [(2, 6, 0, .neg)]]
      ⟨r52, h52, r26⟩
      [(2, true), (5, true), (8, true)] ⟨l2, l5, l8⟩ [[(3, 5)]] r35 (by decide)

set_option maxHeartbeats 2000000 in
/-- **`J64G3b`: `5 < 2` along `u0`, `5` above `4` along `w25` and `β > 0`**: the view `(w25, x 3 - x 0, -N3)` is a
lex cell when `236`, `346` are down along `w25` (rim `0 5 2 6 4`). -/
theorem lexAny_of_j64G3b (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (hv2 : ⟪x 5, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (h52 : ⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫)
    (h54 : 0 < ⟪x 5 - x 4, w25 x⟫) (h7 : ⟪F.N 7, w25 x⟫ < 0) (h8 : ⟪F.N 8, w25 x⟫ < 0) : Gen.LexAny F := by
  obtain ⟨z25, z46, p05, _p35⟩ := j64g_w25 F h4 h5 hv3 hv2.le h52
  obtain ⟨f0, f1, f4, f3, f6, _, _, hb⟩ := j64g_f25 F ha4 ha5 hw hv2.le h52
  obtain ⟨f2, f5⟩ := hb hv2
  have r62 : ⟪x 6, w25 x⟫ < ⟪x 2, w25 x⟫ := by
    rw [inner_sub_left] at z46 h54 z25; linarith
  have r25 : ⟪x 2, w25 x⟫ = ⟪x 5, w25 x⟫ := by rw [inner_sub_left] at z25; linarith
  have r25b : ⟪x 2, x 3 - x 0⟫ < ⟪x 5, x 3 - x 0⟫ := by
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_right, inner_neg_right]; linarith
  have r50 : ⟪x 5, w25 x⟫ < ⟪x 0, w25 x⟫ := by rw [inner_sub_left] at p05; linarith
  have z46b : ⟪x 4, x 3 - x 0⟫ = ⟪x 6, x 3 - x 0⟫ := by
    have := j64g_46 (j64g_63 F h4 h5)
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_right, inner_neg_right, this]
  exact lexAny_of_view F ![.free, .pair 3 0, .nrm 3 false] ![w25 x, 0, 0] rimG1J UG1J DnG1J
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (4, 0, .pos), (5, 0, .pos), (3, 0, .zero), (6, 0, .neg),
      (7, 0, .neg), (8, 0, .neg)]
    ⟨f0, f1, f2, f4, f5, f3, f6, h7, h8⟩
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(6, 2, 0, .neg)], [(2, 5, 0, .zero)], [(2, 5, 1, .neg)],
      [(5, 0, 0, .neg)]]
    ⟨j64g_46 z46, z46b, r62, r25, r25b, r50⟩ [] trivial [] trivial (by decide)

/-! ### The `w24` views (`2` below `5` and `6` along `u0`: the long tail) -/

/-- **`w24` in the cone of `x 5 - x 3`, `x 0 - x 3`**: `s ⟪N, w24⟫ = q t ⟪N, x 5 - x 3⟫ + (s p - q (t - 1)) ⟪N, u0⟫`
(`t (x 5 - x 3) = s (x 0 - x 4) + (t - 1) (x 0 - x 3)`). -/
theorem j64g_dec24 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (N : ℝ³) :
    s * ⟪N, w24 x⟫ = ⟪x 2 - x 4, x 3 - x 0⟫ * t * ⟪N, x 5 - x 3⟫ +
      (s * ⟪x 2 - x 4, x 0 - x 4⟫ - ⟪x 2 - x 4, x 3 - x 0⟫ * (t - 1)) * ⟪N, x 0 - x 3⟫ := by
  have i1 : ⟪N, x 0 - x 3⟫ = -(s * ⟪N, x 4 - x 0⟫ + t * ⟪N, x 5 - x 0⟫) := by
    rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_right, hdec, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have i2 : ⟪N, x 5 - x 3⟫ = ⟪N, x 5 - x 0⟫ - (s * ⟪N, x 4 - x 0⟫ + t * ⟪N, x 5 - x 0⟫) := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, inner_sub_right, hdec, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
  have i3 : ⟪N, x 0 - x 4⟫ = -⟪N, x 4 - x 0⟫ := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right]
  rw [j64g_iw24, i1, i2, i3]; ring

/-- Signs at `w24` (`p, q > 0`): `2 ~ 4 ~ 6` at level 1, `3` below `4`; `012 016 025 046 126` up, `0345` edge-on,
`346` down. -/
theorem j64g_w24 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫) :
    ⟪x 2 - x 4, w24 x⟫ = 0 ∧ ⟪x 6 - x 4, w24 x⟫ = 0 ∧ ⟪x 3 - x 4, w24 x⟫ < 0 ∧
      0 < ⟪F.N 0, w24 x⟫ ∧ 0 < ⟪F.N 1, w24 x⟫ ∧ 0 < ⟪F.N 2, w24 x⟫ ∧ 0 < ⟪F.N 4, w24 x⟫ ∧
      0 < ⟪F.N 5, w24 x⟫ ∧ ⟪F.N 3, w24 x⟫ = 0 ∧ ⟪F.N 8, w24 x⟫ < 0 := by
  have hp := j64g_p F h4 hra
  have e46 := j64g_46 (j64g_63 F h4 h5)
  have hq : 0 < ⟪x 2 - x 4, x 3 - x 0⟫ := by
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
  have e30 : x 3 - x 0 = -(x 0 - x 3) := by abel
  have e64 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, h4, neg_zero]
  have v5 : 0 ≤ ⟪F.N 5, x 0 - x 4⟫ := by
    rw [F.inner_sub 5 0 4, j64e5_ev5 F 4]; nlinarith [F.neg 5 0 (by decide)]
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [j64g_iw24]
  · rw [e30, inner_neg_right]; ring
  · rw [j64g_63 F h4 h5, e64]; ring
  · have a1 : ⟪x 3 - x 4, x 0 - x 3⟫ = -⟪x 3 - x 4, x 3 - x 4⟫ := by
      rw [show x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) by abel, inner_sub_right,
        real_inner_comm (x 0 - x 4) (x 3 - x 4), hra]; ring
    rw [a1, real_inner_comm (x 0 - x 4) (x 3 - x 4), hra]; nlinarith [mul_pos hp hB]
  · nlinarith [mul_pos hp (j64g_up F (t := 0) (a := 0) (b := 3) (by decide) (by decide)),
      mul_pos hq (j64g_up F (t := 0) (a := 0) (b := 4) (by decide) (by decide))]
  · nlinarith [mul_pos hp (j64g_up F (t := 1) (a := 0) (b := 3) (by decide) (by decide)),
      mul_pos hq (j64g_up F (t := 1) (a := 0) (b := 4) (by decide) (by decide))]
  · nlinarith [mul_pos hp (j64g_up F (t := 2) (a := 0) (b := 3) (by decide) (by decide)),
      mul_pos hq (j64g_up F (t := 2) (a := 0) (b := 4) (by decide) (by decide))]
  · rw [j64g_z F (t := 4) (a := 0) (b := 4) (by decide) (by decide)]
    nlinarith [mul_pos hp (j64g_up F (t := 4) (a := 0) (b := 3) (by decide) (by decide))]
  · nlinarith [mul_pos hp (j64g_f5 F ha4 ha5 hw), mul_nonneg hq.le v5]
  · rw [j64g_z F (t := 3) (a := 0) (b := 3) (by decide) (by decide),
      j64g_z F (t := 3) (a := 0) (b := 4) (by decide) (by decide)]; ring
  · nlinarith [mul_pos hp (by linarith [j64g_dn F (t := 8) (a := 0) (b := 3) (by decide) (by decide)] :
      (0 : ℝ) < -⟪F.N 8, x 0 - x 3⟫),
      mul_pos hq (by linarith [j64g_dn F (t := 8) (a := 0) (b := 4) (by decide) (by decide)] :
      (0 : ℝ) < -⟪F.N 8, x 0 - x 4⟫)]

/-- **`235` at or below level along `w24` (Carbon's identity)**: then `236` is down, `3 < 5` along `w24`, `5 < 0`
when `235` is strictly down, and `235` is down along `x 4 - x 0` when it is edge-on along `w24`. -/
theorem j64g_J4a (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫)
    (hn6 : ⟪F.N 6, w24 x⟫ ≤ 0) :
    ⟪F.N 7, w24 x⟫ < 0 ∧ 0 < ⟪x 5 - x 3, w24 x⟫ ∧ (⟪F.N 6, w24 x⟫ < 0 → 0 < ⟪x 0 - x 5, w24 x⟫) ∧
      (⟪F.N 6, w24 x⟫ = 0 → ⟪F.N 6, x 4 - x 0⟫ < 0) := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hp := j64g_p F h4 hra
  have e46 := j64g_46 (j64g_63 F h4 h5)
  have hq : 0 < ⟪x 2 - x 4, x 3 - x 0⟫ := by
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
  set p := ⟪x 2 - x 4, x 0 - x 4⟫ with hpd
  set q := ⟪x 2 - x 4, x 3 - x 0⟫ with hqd
  set μ := s * p - q * (t - 1) with hμ
  have d6 := j64g_dec24 (x := x) hdec (F.N 6)
  rw [j64g_z F (t := 6) (a := 5) (b := 3) (by decide) (by decide)] at d6
  have n60 := j64g_dn F (t := 6) (a := 0) (b := 3) (by decide) (by decide)
  have hm : 0 ≤ μ := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -μ) (by linarith : (0 : ℝ) < -⟪F.N 6, x 0 - x 3⟫),
      mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ -⟪F.N 6, w24 x⟫)]
  obtain ⟨d35, d50⟩ := j64g_350 F hv3
  have qt : 0 < q * t := mul_pos hq ht0
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · have d7 := j64g_dec24 (x := x) hdec (F.N 7)
    have a1 := j64g_dn F (t := 7) (a := 5) (b := 3) (by decide) (by decide)
    have a2 := j64g_dn F (t := 7) (a := 0) (b := 3) (by decide) (by decide)
    have : s * ⟪F.N 7, w24 x⟫ < 0 := by
      rw [d7]; nlinarith [mul_pos qt (by linarith : (0 : ℝ) < -⟪F.N 7, x 5 - x 3⟫),
        mul_nonneg hm (by linarith : (0 : ℝ) ≤ -⟪F.N 7, x 0 - x 3⟫)]
    nlinarith
  · have d := j64g_dec24 (x := x) hdec (x 5 - x 3)
    have p53 : 0 < ⟪x 5 - x 3, x 5 - x 3⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
    have a2 : ⟪x 5 - x 3, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ := inner_sub_left _ _ _
    have : 0 < s * ⟪x 5 - x 3, w24 x⟫ := by
      rw [d, a2]; nlinarith [mul_pos qt p53, mul_nonneg hm (by linarith : (0 : ℝ) ≤ ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫)]
    exact pos_of_mul_pos_right this hs0.le
  · have hm' : 0 < μ := by
      by_contra hc; push Not at hc
      have : μ = 0 := le_antisymm hc hm
      nlinarith [mul_pos hs0 (by linarith : (0 : ℝ) < -⟪F.N 6, w24 x⟫)]
    have d := j64g_dec24 (x := x) hdec (x 0 - x 5)
    have a1 : ⟪x 0 - x 5, x 5 - x 3⟫ = ⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫ := by
      rw [real_inner_comm, show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right, inner_sub_left]; ring
    have a2 : ⟪x 0 - x 5, x 0 - x 3⟫ = ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ := inner_sub_left _ _ _
    have : 0 < s * ⟪x 0 - x 5, w24 x⟫ := by
      rw [d, a1, a2]; nlinarith [mul_nonneg qt.le (by linarith : (0 : ℝ) ≤ ⟪x 3, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫),
        mul_pos hm' (by linarith : (0 : ℝ) < ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫)]
    exact pos_of_mul_pos_right this hs0.le
  · have hm0 : μ = 0 := by
      rw [h] at d6
      rcases mul_eq_zero.mp (show μ * ⟪F.N 6, x 0 - x 3⟫ = 0 by linarith) with h' | h'
      · exact h'
      · exact absurd h' n60.ne
    have ht1 : 1 < t := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos hs0 hp, mul_nonneg hq.le (by linarith : (0 : ℝ) ≤ 1 - t)]
    have i1 : ⟪F.N 6, x 0 - x 3⟫ = -(s * ⟪F.N 6, x 4 - x 0⟫ + t * ⟪F.N 6, x 5 - x 0⟫) := by
      rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_right, hdec, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    have b6 : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
    have a6 : ⟪F.N 6, x 0 - x 3⟫ = F.f 6 (x 0) := by rw [F.inner_sub, F.zero 6 3 (by decide)]; ring
    have P := F.neg 6 0 (by decide)
    rw [a6, b6] at i1
    nlinarith [mul_pos (by linarith : (0 : ℝ) < t - 1) (by linarith : (0 : ℝ) < -F.f 6 (x 0))]

def rimG4b : ZMod 4 → Fin 7 := ![3, 4, 6, 2]
def UG4b : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
def DnG4b : Finset (Fin 9) := {7, 8}

set_option maxHeartbeats 2000000 in
/-- **`J64G4a1`: the long tail with `235` down and `5` above `4` along `w24`**: the view `(w24, x 0 - x 4, -N3)`
is a lex cell (rim `0 5 2 6 4`; `2 ~ 4 ~ 6` at level 1, `6 < 2` along `x 0 - x 4` by `p > 0`). -/
theorem lexAny_of_j64G4a1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫) (hn6 : ⟪F.N 6, w24 x⟫ < 0) (h54 : 0 < ⟪x 5 - x 4, w24 x⟫) :
    Gen.LexAny F := by
  obtain ⟨z24, z64, _, f0, f1, f2, f4, f5, f3, f8⟩ := j64g_w24 F h4 h5 hra ha4 ha5 hw h26
  obtain ⟨f7, _, h05, _⟩ := j64g_J4a F h4 h5 hra hv3 h26 hn6.le
  have p05 := h05 hn6
  have hp := j64g_p F h4 hra
  have e64 : ⟪x 4, x 0 - x 4⟫ = ⟪x 6, x 0 - x 4⟫ := by
    apply j64g_46; rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, h4, neg_zero]
  have r62 : ⟪x 6, w24 x⟫ = ⟪x 2, w24 x⟫ := by rw [inner_sub_left] at z24 z64; linarith
  have r62b : ⟪x 6, x 0 - x 4⟫ < ⟪x 2, x 0 - x 4⟫ := by rw [inner_sub_left] at hp; linarith
  have r25 : ⟪x 2, w24 x⟫ < ⟪x 5, w24 x⟫ := by rw [inner_sub_left] at z24 h54; linarith
  have r50 : ⟪x 5, w24 x⟫ < ⟪x 0, w24 x⟫ := by rw [inner_sub_left] at p05; linarith
  exact lexAny_of_view F ![.free, .pair 0 4, .nrm 3 false] ![w24 x, 0, 0] rimG1J UG1J DnG1J
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (4, 0, .pos), (5, 0, .pos), (3, 0, .zero), (6, 0, .neg),
      (7, 0, .neg), (8, 0, .neg)]
    ⟨f0, f1, f2, f4, f5, f3, hn6, f7, f8⟩
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)], [(2, 5, 0, .neg)],
      [(5, 0, 0, .neg)]]
    ⟨j64g_46 z64, e64, r62, r62b, r25, r50⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 2000000 in
/-- **`J64G4a2`: the long tail with `235` at or below level and `5` below `4` along `w24`**: the view
`(w24, x 4 - x 0, N3)` is a lex cell (rim `3 4 6 2 5`; `235` down at level 2 when edge-on at level 1). -/
theorem lexAny_of_j64G4a2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫) (hn6 : ⟪F.N 6, w24 x⟫ ≤ 0) (h54 : ⟪x 5 - x 4, w24 x⟫ < 0) :
    Gen.LexAny F := by
  obtain ⟨z24, z64, _, f0, f1, f2, f4, f5, f3, f8⟩ := j64g_w24 F h4 h5 hra ha4 ha5 hw h26
  obtain ⟨f7, p35, _, h60⟩ := j64g_J4a F h4 h5 hra hv3 h26 hn6
  have hp := j64g_p F h4 hra
  have l6 : LexPos3 (-⟪F.N 6, w24 x⟫) (-⟪F.N 6, x 4 - x 0⟫) (-⟪F.N 6, F.N 3⟫) := j64g_lexn hn6 h60
  have e64 : ⟪x 4, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫ := j64g_46 h4
  have r35 : ⟪x 3, w24 x⟫ < ⟪x 5, w24 x⟫ := by rw [inner_sub_left] at p35; linarith
  have r52 : ⟪x 5, w24 x⟫ < ⟪x 2, w24 x⟫ := by rw [inner_sub_left] at z24 h54; linarith
  have r26 : ⟪x 2, w24 x⟫ = ⟪x 6, w24 x⟫ := by rw [inner_sub_left] at z24 z64; linarith
  have r26b : ⟪x 2, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, inner_sub_left] at hp; linarith
  exact lexAny_of_view F ![.free, .pair 4 0, .nrm 3 true] ![w24 x, 0, 0] rimG2J UG2J DnG2J
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (4, 0, .pos), (5, 0, .pos), (3, 0, .zero), (7, 0, .neg),
      (8, 0, .neg)]
    ⟨f0, f1, f2, f4, f5, f3, f7, f8⟩
    [[(3, 5, 0, .neg)], [(5, 2, 0, .neg)], [(2, 6, 0, .zero)], [(2, 6, 1, .neg)], [(4, 6, 0, .zero)],
      [(4, 6, 1, .zero)]]
    ⟨r35, r52, r26, r26b, j64g_46 z64, e64⟩ [(6, false)] l6 [] trivial (by decide)

set_option maxHeartbeats 2000000 in
/-- **`J64G4b`: the long tail with `235` up along `w24` and `236` lex-down in `(w24, x 4 - x 0, N3)`**: that view
is a lex cell (rim `3 4 6 2`, no tie: `3 < 2` at level 1, `2 < 6` at level 2, `6 < 4` at level 3). -/
theorem lexAny_of_j64G4b (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫) (hn6 : 0 < ⟪F.N 6, w24 x⟫)
    (l7 : LexPos3 (-⟪F.N 7, w24 x⟫) (-⟪F.N 7, x 4 - x 0⟫) (-⟪F.N 7, F.N 3⟫)) : Gen.LexAny F := by
  obtain ⟨z24, z64, n34, f0, f1, f2, f4, f5, f3, f8⟩ := j64g_w24 F h4 h5 hra ha4 ha5 hw h26
  have hp := j64g_p F h4 hra
  have e64 : ⟪x 4, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫ := j64g_46 h4
  have r32 : ⟪x 3, w24 x⟫ < ⟪x 2, w24 x⟫ := by rw [inner_sub_left] at z24 n34; linarith
  have r26 : ⟪x 2, w24 x⟫ = ⟪x 6, w24 x⟫ := by rw [inner_sub_left] at z24 z64; linarith
  have r26b : ⟪x 2, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, inner_sub_left] at hp; linarith
  exact lexAny_of_view F ![.free, .pair 4 0, .nrm 3 true] ![w24 x, 0, 0] rimG4b UG4b DnG4b
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (4, 0, .pos), (5, 0, .pos), (6, 0, .pos), (3, 0, .zero),
      (8, 0, .neg)]
    ⟨f0, f1, f2, f4, f5, hn6, f3, f8⟩
    [[(3, 2, 0, .neg)], [(2, 6, 0, .zero)], [(2, 6, 1, .neg)], [(4, 6, 0, .zero)], [(4, 6, 1, .zero)]]
    ⟨r32, r26, r26b, j64g_46 z64, e64⟩ [(7, false)] l7 [] trivial (by decide)

/-- **The long tail with `236` not lex-down: a facet cell of `346`** (its neighbours `0345 046 236` are up in
`(w24, x 4 - x 0, N3)`, `346` is down; `236` cannot be edge-on at levels 1 and 2: `⟪N236, w24⟫ = p f236(x 0)` when
`⟪N236, x 0 - x 4⟫ = 0`). -/
theorem facetCellF_of_j64G4b (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (h26 : ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫)
    (l7 : ¬ LexPos3 (-⟪F.N 7, w24 x⟫) (-⟪F.N 7, x 4 - x 0⟫) (-⟪F.N 7, F.N 3⟫)) : Z0.FacetCellF F := by
  obtain ⟨_, _, _, _, _, _, f4, _, f3, f8⟩ := j64g_w24 F h4 h5 hra ha4 ha5 hw h26
  have hp := j64g_p F h4 hra
  have hz : ¬ (⟪F.N 7, w24 x⟫ = 0 ∧ ⟪F.N 7, x 4 - x 0⟫ = 0) := by
    rintro ⟨a, b⟩
    have b' : ⟪F.N 7, x 0 - x 4⟫ = 0 := by
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, b, neg_zero]
    rw [j64g_iw24, b'] at a
    have := j64g_dn F (t := 7) (a := 0) (b := 3) (by decide) (by decide)
    nlinarith [mul_pos hp (by linarith : (0 : ℝ) < -⟪F.N 7, x 0 - x 3⟫)]
  have u7 := j64g_lex_up hz l7
  have hN3 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (ViewGen.N_ne_zero F 3)
  have u3 : LexPos3 ⟪F.N 3, w24 x⟫ ⟪F.N 3, x 4 - x 0⟫ ⟪F.N 3, F.N 3⟫ :=
    Or.inr ⟨f3, Or.inr ⟨j64g_z F (by decide) (by decide), hN3⟩⟩
  have u4 : LexPos3 ⟪F.N 4, w24 x⟫ ⟪F.N 4, x 4 - x 0⟫ ⟪F.N 4, F.N 3⟫ := Or.inl f4
  have d8 : LexPos3 (-⟪F.N 8, w24 x⟫) (-⟪F.N 8, x 4 - x 0⟫) (-⟪F.N 8, F.N 3⟫) := Or.inl (by linarith)
  obtain ⟨ε, ⟨e3, e4, e7, e8⟩⟩ :=
    ((ev_lexPos3 u3).and ((ev_lexPos3 u4).and ((ev_lexPos3 u7).and (ev_lexPos3 d8)))).exists
  set v : ℝ³ := w24 x + ε • (x 4 - x 0) + ε ^ 2 • F.N 3 with hv
  have iv : ∀ N : ℝ³, ⟪N, v⟫ = ⟪N, w24 x⟫ + ε * ⟪N, x 4 - x 0⟫ + ε ^ 2 * ⟪N, F.N 3⟫ := by
    intro N; rw [hv, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine ⟨8, -v, ?_, fun s hs => ?_⟩
  · rw [inner_neg_right, iv]; linarith
  · have : s = 3 ∨ s = 4 ∨ s = 7 := by
      simp only [Z0.nb, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at hs; tauto
    rcases this with rfl | rfl | rfl <;> rw [inner_neg_right, iv] <;> linarith

/-! ### What the `5`-valley views leave -/

/-- **What `J64G1 … J64G4b` and the `346` facet cell leave in the `5`-valley off the double wall** (on the `64` tie
with the right angle `0 4 3`, `a4, a5 ≥ 1` not both `1`, `5` at or below `2` and `3` along `e5`): a tie of `2` with
`5`, or (`2` below `5`) with `6` along `u0`; for `5 < 2` and `6 ≤ 2` along `u0`: `5 ~ 4` along `w25`, or `5` above `4` along `w25` with `2 ~ 5` along `e5`, or `c ≤ 0` with `236` (or, `5` above `4`, `346`) not
down along `w25`; for the long tail (`2` below `5` and `6`): `235` at or below level along `w24` with `5 ~ 4`
along `w24`, or `235` edge-on along `w24` and `5` above `4`. -/
def J64GL {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 → (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ → ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ →
    ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) ∨
    (⟪x 5, x 0 - x 3⟫ < ⟪x 2, x 0 - x 3⟫ ∧ ⟪x 6, x 0 - x 3⟫ ≤ ⟪x 2, x 0 - x 3⟫ ∧
      (⟪x 5 - x 4, w25 x⟫ = 0 ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) ∨
        (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
          (0 ≤ ⟪F.N 7, w25 x⟫ ∨ (0 < ⟪x 5 - x 4, w25 x⟫ ∧ 0 ≤ ⟪F.N 8, w25 x⟫))))) ∨
    (⟪x 2, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 2, x 0 - x 3⟫ < ⟪x 6, x 0 - x 3⟫ ∧ ⟪F.N 6, w24 x⟫ ≤ 0 ∧
      (⟪x 5 - x 4, w24 x⟫ = 0 ∨ (⟪F.N 6, w24 x⟫ = 0 ∧ 0 < ⟪x 5 - x 4, w24 x⟫)))

/-- **Without a lex cell and a facet cell the `5`-valley satisfies `J64GL`** (Carbon A97 Theorem 2.4, refereed). -/
theorem j64GL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hC : ¬ Z0.FacetCellF F) : J64GL F := by
  intro h4 h5 hra ha4 ha5 hw hv2 hv3
  rcases lt_trichotomy ⟪x 2, x 0 - x 3⟫ ⟪x 5, x 0 - x 3⟫ with h25 | h25 | h25
  · rcases lt_trichotomy ⟪x 2, x 0 - x 3⟫ ⟪x 6, x 0 - x 3⟫ with h26 | h26 | h26
    · by_cases n6 : ⟪F.N 6, w24 x⟫ ≤ 0
      · rcases lt_trichotomy ⟪x 5 - x 4, w24 x⟫ 0 with r | r | r
        · exact absurd (lexAny_of_j64G4a2 F h4 h5 hra ha4 ha5 hw hv3 h26 n6 r) hL
        · exact Or.inr (Or.inr (Or.inr ⟨h25, h26, n6, Or.inl r⟩))
        · rcases n6.lt_or_eq with n6' | n6'
          · exact absurd (lexAny_of_j64G4a1 F h4 h5 hra ha4 ha5 hw hv3 h26 n6' r) hL
          · exact Or.inr (Or.inr (Or.inr ⟨h25, h26, n6, Or.inr ⟨n6', r⟩⟩))
      · push Not at n6
        by_cases l7 : LexPos3 (-⟪F.N 7, w24 x⟫) (-⟪F.N 7, x 4 - x 0⟫) (-⟪F.N 7, F.N 3⟫)
        · exact absurd (lexAny_of_j64G4b F h4 h5 hra ha4 ha5 hw h26 n6 l7) hL
        · exact absurd (facetCellF_of_j64G4b F h4 h5 hra ha4 ha5 hw h26 l7) hC
    · exact Or.inr (Or.inl ⟨h25, h26⟩)
    · exact absurd (lexAny_of_j64G1 F h4 h5 ha4 ha5 hw hv3 h26 h25) hL
  · exact Or.inl h25
  · rcases lt_or_ge ⟪x 2, x 0 - x 3⟫ ⟪x 6, x 0 - x 3⟫ with h26 | h26
    · exact absurd (lexAny_of_j64G2 F h4 h5 ha4 ha5 hw hv3 h25 h26) hL
    · refine Or.inr (Or.inr (Or.inl ⟨h25, h26, ?_⟩))
      have hc : ¬ (⟪F.N 7, w25 x⟫ < 0 ∧ ⟪F.N 8, w25 x⟫ < 0) → ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
        intro h; by_contra hc; push Not at hc; exact h (j64g_78 F hra hc hv2 h25)
      rcases lt_trichotomy ⟪x 5 - x 4, w25 x⟫ 0 with r | r | r
      · by_cases h7 : ⟪F.N 7, w25 x⟫ < 0
        · exact absurd (lexAny_of_j64G3a F h4 h5 ha4 ha5 hw hv3 hv2 h25 r h7) hL
        · exact Or.inr (Or.inr ⟨hc (fun h => h7 h.1), Or.inl (not_lt.mp h7)⟩)
      · exact Or.inl r
      · rcases hv2.lt_or_eq with b | b
        · by_cases h78 : ⟪F.N 7, w25 x⟫ < 0 ∧ ⟪F.N 8, w25 x⟫ < 0
          · exact absurd (lexAny_of_j64G3b F h4 h5 ha4 ha5 hw hv3 b h25 r h78.1 h78.2) hL
          · refine Or.inr (Or.inr ⟨hc h78, ?_⟩)
            rcases not_and_or.mp h78 with h | h
            · exact Or.inl (not_lt.mp h)
            · exact Or.inr ⟨r, not_lt.mp h⟩
        · exact Or.inr (Or.inl ⟨r, b.symm⟩)

/-- `FacetCellF` transports along `π24` (`σ24` maps the neighbour table to itself). -/
theorem j64g_fc_sym (F : S0xFac 9 s0x_S24 x) (h : Z0.FacetCellF (Sym.sym24 F)) : Z0.FacetCellF F := by
  obtain ⟨t, u, h1, h2⟩ := h
  have key : ∀ t s : Fin 9, s ∈ Z0.nb (Sym.sig24 t) → Sym.sig24 s ∈ Z0.nb t := by decide
  have inv : ∀ s : Fin 9, Sym.sig24 (Sym.sig24 s) = s := by decide
  refine ⟨Sym.sig24 t, u, h1, fun s hs => ?_⟩
  have := h2 (Sym.sig24 s) (key t s hs)
  have e : (Sym.sym24 F).N (Sym.sig24 s) = F.N s := by
    change F.N (Sym.sig24 (Sym.sig24 s)) = F.N s; rw [inv]
  rwa [e] at this

/-- The `5`-valley narrowing on both sides: `J64GL F` (the `64` tie) and `J64GL (π24 F)` (the `52` tie). -/
def J64RightG {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL F ∧ J64GL (Sym.sym24 F)

/-- **Without a lex cell and a facet cell, `J64RightG F`** (`j64GL_of` for `F` and `π24 F`). -/
theorem j64RightG_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hC : ¬ Z0.FacetCellF F) : J64RightG F :=
  ⟨j64GL_of F hL hC, j64GL_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h)) (fun h => hC (j64g_fc_sym F h))⟩

/-- `Q45ResWR38` with the `5`-valley of the right-angle ties narrowed (`J64RightG`). -/
def Q45ResWR43 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR38 F ∧ J64RightG F

/-- **On the hole, `Q45ResWR38 ⊆ Q45ResWR43`** (`j64RightG_of`). -/
theorem q45ResWR43_of_R38 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR38 F) (hF : HoleFull x F) : Q45ResWR43 F :=
  ⟨hr, j64RightG_of F hF.1.2.2.2.1 hF.1.2.1⟩

/-- [OPEN] **The special piece with the `5`-valley of the right-angle ties narrowed, Rupert form**:
`OpenSpecialR38` with `Q45ResWR43` in place of `Q45ResWR38` (equivalent to it: `openSpecialR43_iff_R38`). -/
def OpenSpecialR43 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR43 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR43 ↔ OpenSpecialR38` (`q45ResWR43_of_R38`; the other direction is
`Q45ResWR43 ⊆ Q45ResWR38`). -/
theorem openSpecialR43_iff_R38 : OpenSpecialR43 ↔ OpenSpecialR38 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR43_of_R38 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR43 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R43 (h : OpenSpecialR43) : OpenSpecialQU :=
  openSpecialQU_of_R38 (openSpecialR43_iff_R38.1 h)

/-- [PROVED] Generic + special (`5`-valley of the right-angle ties narrowed) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R43 (h1 : OpenOB1) (h2 : OpenSpecialR43) : Open24Rupert :=
  open24Rupert_of_split_R38 h1 (openSpecialR43_iff_R38.1 h2)

end IJ64G

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR43` (J64CARBON). -/
theorem open24Rupert_of_cellCoverEmpty28_R43 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR43) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R38 hN (OSpec.openSpecialR43_iff_R38.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR43`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R43 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR43) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R38 hN (OSpec.openSpecialR43_iff_R38.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR43`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R43 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR43) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R38 hN (OSpec.openSpecialR43_iff_R38.1 hS)

end Minimality.T24.Cell
