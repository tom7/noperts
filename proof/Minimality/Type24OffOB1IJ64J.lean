module

public import Minimality.Type24OffOB1IJ64I

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the J64 tie pieces `T26` and `HLa` split by derived views (job J64T)

nopert229 notes/RESMAP-OFFOB1.md section J64T.  The two codimension-1 pieces of `J64IL` (IJ64I) with `c > 0`:
* **`T26`** (off the wall, off the valley, the tie `2 ~ 6` along `e5`): `x 2 - x 6 ⊥ e5` lies in
  `span(N025, N0345) = e5^⊥`, so the level-2 tie break of the `E5B` view is forced when `x 2 - x 6` is in the cone
  of `N025, N0345`.  Off that cone (`⟪x 2 - x 6, x 0 - x 2⟫ < 0`) the view `(e5, x 0 - x 2, x 0 - x 1)` is a lex
  cell (`lexAny_of_j64T02`: level 2 lies in the plane `025`, so it reads the `N0345` coefficient only).  In the cone
  the diagonal view `(x 4 - x 2, x 6 - x 4, e5)` (`x 4 - x 2 ⊥ e5` on `T26`) is a lex cell given its rim letters:
  `lexAny_of_j64T42a` (`016` down along `x 4 - x 2`, rim `0 5 3 6`) and `lexAny_of_j64T42b` (`016` lex-up, rim
  `0 1 6 3 5`).
* **`HLa`** (double wall, the tie `0 ~ 1` along `d = x 2 - x 6`): `025` and `235` both overhanging
  (`⟪N, x 4 - x 6⟫ < 0`) is the facet cell of `0345` (`facetCellF_of_j64j_ov`, any configuration); otherwise the
  edge view along the bottom edge `16`, `(x 1 - x 6, x 4 - x 6, x 4 - x 6)`, is a lex cell given its letters
  (`lexAny_of_j64Ea`, rim `0 1 2 5 3 4`).
What is left (`J64JL`): the letters of these views that are not derived here (all held on every sampled point
except the `5 ~ 2` tie along `x 1 - x 6`, which the sampler hits on the double tie `T52`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64J
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

def rimT02 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def UT02 : Finset (Fin 9) := {2, 3, 6, 7, 8}
def DnT02 : Finset (Fin 9) := {0, 1, 4, 5}

set_option maxHeartbeats 1000000 in
/-- **`J64T02`**: with the right angle `0 4 3`, `c > 0`, `a5 ≥ 1`, the tie `2 ~ 6` along `e5` and
`⟪x 2 - x 6, x 0 - x 2⟫ < 0`, the view `(e5, x 0 - x 2, x 0 - x 1)` is a lex cell (the `E5B` pattern; `025` is
edge-on at levels 1, 2 and up at level 3; `2 < 6` at level 2). -/
theorem lexAny_of_j64T02 (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ha5 : 1 ≤ oblX0 x 5) (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫)
    (hq : ⟪x 2 - x 6, x 0 - x 2⟫ < 0) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).1 hc
  obtain ⟨k7, k8⟩ := j64e5_quad F hdec
  have q7 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [k7]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 7 0 (by decide)] :
        (0 : ℝ) < -F.f 7 (x 0)), mul_pos hs0 (by linarith [F.neg 7 4 (by decide)] : (0 : ℝ) < -F.f 7 (x 4))]
    exact pos_of_mul_pos_right this ht0.le
  have q8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [k8]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 8 0 (by decide)] :
        (0 : ℝ) < -F.f 8 (x 0))]
    exact pos_of_mul_pos_right this ht0.le
  have l5 : LexPos3 (-⟪F.N 5, x 5 - x 0⟫) (-⟪F.N 5, x 0 - x 2⟫) (-⟪F.N 5, x 0 - x 1⟫) := by
    have v5 : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
      rw [F.inner_sub 5 5 0, j64e5_ev5 F 5]; ring
    rcases ha5.lt_or_eq with h | h
    · left; rw [v5]; nlinarith [F.neg 5 0 (by decide)]
    · right; refine ⟨by rw [v5, ← h]; ring, Or.inl ?_⟩
      rw [F.inner_sub 5 0 2, F.zero 5 2 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have r04 : ⟪x 0, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by
    have := hc; rw [inner_sub_left] at this; linarith
  have r26 : ⟪x 2, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫ := by
    have := hq; rw [inner_sub_left] at this; linarith
  exact lexAny_of_view F ![.pair 5 0, .pair 0 2, .pair 0 1] 0 rimT02 UT02 DnT02
    [(7, 0, .pos), (8, 0, .pos)] ⟨q7, q8⟩ [[(0, 4, 0, .neg)], [(2, 6, 0, .zero)], [(2, 6, 1, .neg)]]
    ⟨r04, h62.symm, r26⟩ [(5, false)] l5 [] trivial (by decide)

/-- On the tie `2 ~ 6` along `e5` (and `x 6 - x 4 ⊥ e5`), `0 ~ 5` along `x 4 - x 2` and along `x 6 - x 4`. -/
theorem j64j_05 (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) :
    ⟪x 0, x 4 - x 2⟫ = ⟪x 5, x 4 - x 2⟫ ∧ ⟪x 0, x 6 - x 4⟫ = ⟪x 5, x 6 - x 4⟫ := by
  have e1 : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have e2 : ⟪x 5 - x 0, x 2 - x 6⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left]; linarith
  have e3 : ⟪x 5 - x 0, x 4 - x 2⟫ = 0 := by
    rw [show x 4 - x 2 = -((x 6 - x 4) + (x 2 - x 6)) by abel, inner_neg_right, inner_add_right, e1, e2]; ring
  rw [inner_sub_left] at e1 e3
  constructor <;> linarith

def rimT42a : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def UT42a : Finset (Fin 9) := {3, 4, 8}
def DnT42a : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}

set_option maxHeartbeats 1000000 in
/-- **`J64T42a`**: on the tie `2 ~ 6` along `e5` with `x 6 - x 4 ⊥ e5`, `016` down along `x 4 - x 2` and `5` below
`3` along `x 4 - x 2`, the view `(x 4 - x 2, x 6 - x 4, e5)` is a lex cell (up `0345 046 346`, rim `0 5 3 6`;
`0 ~ 5` at levels 1, 2, `0 < 5` at level 3). -/
theorem lexAny_of_j64T42a (F : S0xFac 9 s0x_S24 x) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) (hN1 : ⟪F.N 1, x 4 - x 2⟫ < 0)
    (h53 : ⟪x 5, x 4 - x 2⟫ < ⟪x 3, x 4 - x 2⟫) : Gen.LexAny F := by
  obtain ⟨z0, z1⟩ := j64j_05 h5 h62
  exact lexAny_of_view F ![.pair 4 2, .pair 6 4, .pair 5 0] 0 rimT42a UT42a DnT42a
    [(1, 0, .neg)] hN1 [[(0, 5, 0, .zero)], [(0, 5, 1, .zero)], [(5, 3, 0, .neg)]] ⟨z0, z1, h53⟩
    [] trivial [] trivial (by decide)

def rimT42b : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def UT42b : Finset (Fin 9) := {1, 3, 4, 8}
def DnT42b : Finset (Fin 9) := {0, 2, 5, 6, 7}

set_option maxHeartbeats 2000000 in
/-- **`J64T42b`**: as `J64T42a` with `016` not down along `x 4 - x 2` (then lex-up: `⟪N016, x 6 - x 4⟫ > 0`), rim
`0 1 6 3 5`; the letters along `x 4 - x 2`: `5 < 3` and not both `1` and `3` local maxima (`3 < 6`, `1 < 6` or
`1 < 0`). -/
theorem lexAny_of_j64T42b (F : S0xFac 9 s0x_S24 x) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) (hN1 : 0 ≤ ⟪F.N 1, x 4 - x 2⟫)
    (h53 : ⟪x 5, x 4 - x 2⟫ < ⟪x 3, x 4 - x 2⟫)
    (hl : ⟪x 3, x 4 - x 2⟫ < ⟪x 6, x 4 - x 2⟫ ∨ ⟪x 1, x 4 - x 2⟫ < ⟪x 6, x 4 - x 2⟫ ∨
      ⟪x 1, x 4 - x 2⟫ < ⟪x 0, x 4 - x 2⟫) : Gen.LexAny F := by
  obtain ⟨z0, z1⟩ := j64j_05 h5 h62
  have l1 : LexPos3 ⟪F.N 1, x 4 - x 2⟫ ⟪F.N 1, x 6 - x 4⟫ ⟪F.N 1, x 5 - x 0⟫ :=
    j64g_lex hN1 (fun _ => j64g_up F (t := 1) (a := 6) (b := 4) (by decide) (by decide))
  exact lexAny_of_view F ![.pair 4 2, .pair 6 4, .pair 5 0] 0 rimT42b UT42b DnT42b
    [] trivial
    [[(0, 5, 0, .zero)], [(0, 5, 1, .zero)], [(5, 3, 0, .neg)], [(3, 6, 0, .neg), (1, 6, 0, .neg), (1, 0, 0, .neg)]]
    ⟨z0, z1, h53, hl⟩ [(1, true)] l1 [] trivial (by decide)

/-- **The facet cell of `0345` from two overhangs** (any configuration): if `025` and `235` both face away from
`x 4 - x 6` (`⟪N, x 4 - x 6⟫ < 0`), the direction `x 4 - x 6 + ε (x 5 - x 6)` (small `ε > 0`) sees `0345` and none
of its neighbours `025 046 235 346` (`046`, `346` contain `4` and `6`; `5` is off both). -/
theorem facetCellF_of_j64j_ov (F : S0xFac 9 s0x_S24 x) (o2 : ⟪F.N 2, x 4 - x 6⟫ < 0)
    (o6 : ⟪F.N 6, x 4 - x 6⟫ < 0) : Z0.FacetCellF F := by
  have u3 : LexPos3 ⟪F.N 3, x 4 - x 6⟫ ⟪F.N 3, x 5 - x 6⟫ 0 :=
    Or.inl (j64g_up F (t := 3) (a := 4) (b := 6) (by decide) (by decide))
  have d4 : LexPos3 (-⟪F.N 4, x 4 - x 6⟫) (-⟪F.N 4, x 5 - x 6⟫) (-0) :=
    j64g_lexn (j64g_z F (t := 4) (a := 4) (b := 6) (by decide) (by decide)).le
      (fun _ => j64g_dn F (t := 4) (a := 5) (b := 6) (by decide) (by decide))
  have d8 : LexPos3 (-⟪F.N 8, x 4 - x 6⟫) (-⟪F.N 8, x 5 - x 6⟫) (-0) :=
    j64g_lexn (j64g_z F (t := 8) (a := 4) (b := 6) (by decide) (by decide)).le
      (fun _ => j64g_dn F (t := 8) (a := 5) (b := 6) (by decide) (by decide))
  have d2 : LexPos3 (-⟪F.N 2, x 4 - x 6⟫) (-⟪F.N 2, x 5 - x 6⟫) (-0) := j64g_lexn o2.le (fun h => absurd h o2.ne)
  have d6 : LexPos3 (-⟪F.N 6, x 4 - x 6⟫) (-⟪F.N 6, x 5 - x 6⟫) (-0) := j64g_lexn o6.le (fun h => absurd h o6.ne)
  obtain ⟨ε, ⟨e3, e4, e8, e2, e6⟩⟩ :=
    ((ev_lexPos3 u3).and ((ev_lexPos3 d4).and ((ev_lexPos3 d8).and ((ev_lexPos3 d2).and
      (ev_lexPos3 d6))))).exists
  set v : ℝ³ := (x 4 - x 6) + ε • (x 5 - x 6) with hv
  have iv : ∀ N : ℝ³, ⟪N, v⟫ = ⟪N, x 4 - x 6⟫ + ε * ⟪N, x 5 - x 6⟫ := by
    intro N; rw [hv, inner_add_right, real_inner_smul_right]
  refine ⟨3, v, ?_, fun s hs => ?_⟩
  · rw [iv]; linarith
  · have : s = 4 ∨ s = 8 ∨ s = 6 ∨ s = 2 := by
      simp only [Z0.nb, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at hs; tauto
    rcases this with rfl | rfl | rfl | rfl <;> rw [iv] <;> linarith

/-- `0345` is edge-on along the bottom edge `x 1 - x 6` of the double wall (as `j64h_n3d`). -/
theorem j64j_n3m (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) : ⟪F.N 3, x 1 - x 6⟫ = 0 := by
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have e := j64h_dec F ha4 ha5 hra (j64h_n5b F (a := 1) (b := 6) (by decide) (by decide)) (F.N 3)
  rw [j64g_z F (t := 3) (a := 0) (b := 4) (by decide) (by decide),
    j64g_z F (t := 3) (a := 3) (b := 4) (by decide) (by decide)] at e
  have : ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪F.N 3, x 1 - x 6⟫ = 0 := by rw [e]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_pos hA hB).ne'
  · exact h

/-- `4` below `3` along `x 1 - x 6` on the double wall (cube-corner coordinates of `x 1 - x 6`). -/
theorem j64j_43m (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) : ⟪x 4, x 1 - x 6⟫ < ⟪x 3, x 1 - x 6⟫ := by
  have p1 := j64h_pos F ha4 ha5 hra (j64h_n5b F (a := 1) (b := 6) (by decide) (by decide))
  have hb1 := p1.2 (j64g_dn F (t := 4) (a := 1) (b := 6) (by decide) (by decide))
  rw [real_inner_comm, inner_sub_left] at hb1
  linarith

/-- The letters of the `16` edge view on the double wall (`m = x 1 - x 6`): `025` up and `235` down along `m`,
`3 < 5 < 2 < 1 < 0` along `m`. -/
def J64EaLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 2, x 1 - x 6⟫ ∧ ⟪F.N 6, x 1 - x 6⟫ < 0 ∧ ⟪x 3, x 1 - x 6⟫ < ⟪x 5, x 1 - x 6⟫ ∧
    ⟪x 5, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ ∧ ⟪x 2, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫ ∧
    ⟪x 1, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫

def rimEa : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]
def UEa : Finset (Fin 9) := {0, 2, 3}
def DnEa : Finset (Fin 9) := {1, 4, 5, 6, 7, 8}

set_option maxHeartbeats 2000000 in
/-- **`J64Ea`**: on the double wall with the right angle `0 4 3` and the letters `J64EaLet`, the edge view along
the bottom edge `16`, `(x 1 - x 6, x 4 - x 6, x 4 - x 6)`, is a lex cell (up `012 025 0345`: `016 126 0345` are
edge-on along `x 1 - x 6` and decided by the vertical edge `x 4 - x 6`; rim `0 1 2 5 3 4`, monotone from `4` to
`0`). -/
theorem lexAny_of_j64Ea (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hE : J64EaLet F) : Gen.LexAny F := by
  obtain ⟨u2, u6, h35, h52, h21, h10⟩ := hE
  exact lexAny_of_view F ![.pair 1 6, .pair 4 6, .pair 4 6] 0 rimEa UEa DnEa
    [(2, 0, .pos), (6, 0, .neg), (3, 0, .zero)] ⟨u2, u6, j64j_n3m F ha4 ha5 hra⟩
    [[(4, 3, 0, .neg)], [(3, 5, 0, .neg)], [(5, 2, 0, .neg)], [(2, 1, 0, .neg)], [(1, 0, 0, .neg)]]
    ⟨j64j_43m F ha4 ha5 hra, h35, h52, h21, h10⟩ [] trivial [] trivial (by decide)

end IJ64J

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64JRes
open Minimality.LexCell

/-- The letters of the `T26` diagonal views (`v = x 4 - x 2`): `5 < 3` along `v`, and `016` down along `v` or
not both `1` and `3` local maxima of the rim `0 1 6 3 5`. -/
def J64T42Let {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 5, x 4 - x 2⟫ < ⟪x 3, x 4 - x 2⟫ ∧
    (⟪F.N 1, x 4 - x 2⟫ < 0 ∨ ⟪x 3, x 4 - x 2⟫ < ⟪x 6, x 4 - x 2⟫ ∨ ⟪x 1, x 4 - x 2⟫ < ⟪x 6, x 4 - x 2⟫ ∨
      ⟪x 1, x 4 - x 2⟫ < ⟪x 0, x 4 - x 2⟫)

/-- **The residue of the right-angle `64` tie after J64T** (`J64IL` with its `HLa` and `T26` pieces narrowed): on
the tie with the right angle `0 4 3`, `a4, a5 ≥ 1` and the two `OW` conditions: `HLa` without the two overhangs and
without the `16` edge-view letters; or off the double wall the `5`-valley, the `c ≤ 0` pieces of `J64IL`, or `T26`
with `x 2 - x 6` in the cone of `N025, N0345` (`⟪x 2 - x 6, x 0 - x 2⟫ ≥ 0`) and without the diagonal-view letters.
A condition on `x` alone; `_F` only fixes the labelling. -/
def J64JL {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 ∧ 0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 0, x 2 - x 6⟫ = ⟪x 1, x 2 - x 6⟫ ∧
      ¬ (⟪F.N 2, x 4 - x 6⟫ < 0 ∧ ⟪F.N 6, x 4 - x 6⟫ < 0) ∧ ¬ J64EaLet F) ∨
    ((1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧
      ((⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
         (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∨ ⟪F.N 7, x 5 - x 0⟫ = 0 ∨
           (⟪x 2, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ ∧ ⟪x 0, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
             ⟪x 3, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫))) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ ∧
         0 ≤ ⟪x 2 - x 6, x 0 - x 2⟫ ∧ ¬ J64T42Let F)))

/-- **Without a lex cell or a facet cell the right-angle `64` tie satisfies `J64JL`** (`j64IL_of`,
`facetCellF_of_j64j_ov`, `lexAny_of_j64Ea`, `lexAny_of_j64T02`, `lexAny_of_j64T42a / b`). -/
theorem j64JL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hC : ¬ Z0.FacetCellF F) : J64JL F := by
  intro h4 h5 hra ha4 ha5 hw1 hw2
  rcases j64IL_of F hL h4 h5 hra ha4 ha5 hw1 hw2 with ⟨e4, e5, hc, h01⟩ | ⟨hoff, hv | hsm | ⟨hv, hc, h62⟩⟩
  · exact Or.inl ⟨e4, e5, hc, h01, fun ⟨o2, o6⟩ => hC (facetCellF_of_j64j_ov F o2 o6),
      fun hE => hL (lexAny_of_j64Ea F e4 e5 hra hE)⟩
  · exact Or.inr ⟨hoff, Or.inl hv⟩
  · exact Or.inr ⟨hoff, Or.inr (Or.inl hsm)⟩
  · refine Or.inr ⟨hoff, Or.inr (Or.inr ⟨hv, hc, h62, ?_, ?_⟩)⟩
    · by_contra hq; push Not at hq
      exact hL (lexAny_of_j64T02 F hra hc ha5 h62 hq)
    · rintro ⟨h53, hN | hl⟩
      · exact hL (lexAny_of_j64T42a F h5 h62 hN h53)
      · rcases lt_or_ge ⟪F.N 1, x 4 - x 2⟫ 0 with hN | hN
        · exact hL (lexAny_of_j64T42a F h5 h62 hN h53)
        · exact hL (lexAny_of_j64T42b F h5 h62 hN h53 hl)

/-- The residue on both sides: `J64JL F` (the `64` tie) and `J64JL (π24 F)` (the `52` tie). -/
def J64RightJ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64JL F ∧ J64JL (Sym.sym24 F)

/-- **Without a lex cell or a facet cell, `J64RightJ F`** (`j64JL_of` for `F` and `π24 F`). -/
theorem j64RightJ_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hC : ¬ Z0.FacetCellF F) : J64RightJ F :=
  ⟨j64JL_of F hL hC, j64JL_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h)) (fun h => hC (j64g_fc_sym F h))⟩

/-- `Q45ResWR48` with the right-angle residue narrowed by J64T (`J64RightJ`). -/
def Q45ResWR50 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR48 F ∧ J64RightJ F

/-- **On the hole, `Q45ResWR48 ⊆ Q45ResWR50`** (`j64RightJ_of`). -/
theorem q45ResWR50_of_R48 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR48 F) (hF : HoleFull x F) : Q45ResWR50 F :=
  ⟨hr, j64RightJ_of F hF.1.2.2.2.1 hF.1.2.1⟩

/-- [OPEN] **The special piece with the right-angle residue narrowed by J64T, Rupert form**: `OpenSpecialR48` with
`Q45ResWR50` in place of `Q45ResWR48` (equivalent to it: `openSpecialR50_iff_R48`). -/
def OpenSpecialR50 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR50 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR50 ↔ OpenSpecialR48` (`q45ResWR50_of_R48`; the other direction is
`Q45ResWR50 ⊆ Q45ResWR48`). -/
theorem openSpecialR50_iff_R48 : OpenSpecialR50 ↔ OpenSpecialR48 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR50_of_R48 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR50 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R50 (h : OpenSpecialR50) : OpenSpecialQU :=
  openSpecialQU_of_R48 (openSpecialR50_iff_R48.1 h)

/-- [PROVED] Generic + special (right-angle residue narrowed by J64T) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R50 (h1 : OpenOB1) (h2 : OpenSpecialR50) : Open24Rupert :=
  open24Rupert_of_split_R48 h1 (openSpecialR50_iff_R48.1 h2)

end IJ64JRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR50` (J64T). -/
theorem open24Rupert_of_cellCoverEmpty28_R50 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR50) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R48 hN (OSpec.openSpecialR50_iff_R48.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR50`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R50 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR50) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R48 hN (OSpec.openSpecialR50_iff_R48.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR50`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R50 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR50) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R48 hN (OSpec.openSpecialR50_iff_R48.1 hS)

end Minimality.T24.Cell
