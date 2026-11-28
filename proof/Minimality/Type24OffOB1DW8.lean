module

public import Minimality.Type24OffOB1DW7

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the end-on Split view on `DwRA45` (job OSPEC37)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2y (numerics: tools/genleaves/runs/ospec37).  `dw8_ra45F` (OSPEC36)
leaves `DwRA45G`, the corner `DwRA45` without the lex views A, A', B, B'.  On all of `DwRA45` with
`⟪x 3 - x 0, x 2 - x 6⟫ ≠ 0` a Split certificate exists at one explicit three-level view:

- **Lemma EOS (end-on Split, generic, `splitAny_of_endOnLex`)**: a cell `c` of the facet arrangement, base edge
  `a → a + 1`, apex `cc`, levels `(r, u, v)` with `r` parallel to the base edge.  Facet signs, the rim depths on the two
  arcs and the base-edge determinants (at `u`, `v`; at `r` they all vanish) decided lexicographically give
  `Gen.SplitAny F` at `r + η u + η² v`, small `η > 0`.
- **The view** (`dw9_split`, `⟪x 3 - x 0, x 2 - x 6⟫ > 0`): `r = x 6 - x 2` (the bottom edge `26` end-on), `u = y`
  (`y = |q|² (x 2 - x 1) - ⟪x 2 - x 1, q⟫ q`, `q = x 2 - x 6`: horizontal, perpendicular to `26`), `v = x 4 - x 6`
  (vertical); cell rim `0 1 6 2 3 5`, up `016 0345 046 236 346`, base edge `6 → 2`, apex `0`.  Edge-on at `r`:
  `0345` (up by `v`), `126` (down by `v`), `236` (up by `y`, `-f7(x 1) > 0`).  Depths: `2 3 5` below `0` at `r`, `6`
  above at `r`, `1` tied with `0` at `r` (`τ = 0`) and above by `y` (`σ < 0`).  Determinants in the oblique frame
  `(g0, g2, g6)`: at `y` the top vertices `0 3 5` tie (`|q|² Δ`), broken by `v` (`S Δ` against `(S - b3 - c3) Δ`,
  `(S - b5 - c5) Δ`).  No letter.  Mirror `dw9_split_sym` (`< 0`): `r = x 2 - x 6`, rim `0 1 2 6 3 4`.
- **`σ ≠ 0`** (`dw9_sigma_ne`): `σ = τ = 0` would make `x 0 - x 1 = x 4 - x 6` and put `x 4` on the facet `016`.
- Left (`dw9_ra45G`): **`DwRA45M`** = `DwRA45G` on the mirror stratum `⟪x 3 - x 0, x 2 - x 6⟫ = 0` (codim one in the
  chart; sampled: Edge-Plane only).

Residue: `Q45ResWQY` / **`OpenSpecialQY`** (`openSpecialQY_iff_QX`), `Q45ResWR2Y` / **`OpenSpecialR2Y`**
(`openSpecialR2Y_iff_R2X`); chains `..._QY`, `..._R2Y`.
-/

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-- The base-edge determinant of a rim `X` with base edge `a → a + 1` at the vertex `j` and the view `w`. -/
noncomputable def baseDet {k : ℕ} (X : ZMod k → ℝ³) (a j : ZMod k) (w : ℝ³) : ℝ :=
  Split.det3 (X j - X a) (X (a + 1) - X a) w

theorem abs_lt_abs_of_rho {ρ X Y : ℝ} (h1 : 0 < ρ * (Y - X)) (h2 : 0 < ρ * (Y + X)) : |X| < |Y| := by
  rcases lt_trichotomy ρ 0 with hρ | hρ | hρ
  · have a1 : Y - X < 0 := by nlinarith
    have a2 : Y + X < 0 := by nlinarith
    rw [abs_of_neg (by linarith : Y < 0)]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · subst hρ; simp at h1
  · have a1 : 0 < Y - X := by nlinarith
    have a2 : 0 < Y + X := by nlinarith
    rw [abs_of_pos (by linarith : 0 < Y)]
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **Lemma EOS (end-on Split view)**: levels `(r, u, v)` with `r` parallel to the base edge `a → a + 1` of the rim of
a cell `c`; the facet signs, the base-edge determinants against the apex `cc` (orientation `ρ`) and the depths of the
two arcs relative to `cc` are decided lexicographically.  Then `r + η u + η² v` carries a strict-apex certificate in
the open cell for small `η > 0`, so `Gen.SplitAny F`.  At `r` every base-edge determinant vanishes, so the
determinant rows start at `u`. -/
theorem splitAny_of_endOnLex (F : S0xFac 9 s0x_S24 x) (c : Cell24) {a cc : ZMod c.k} (h1 : cc ≠ a)
    (h2 : cc ≠ a + 1) {r u v : ℝ³} (κ : ℝ) (hr : r = κ • (x (c.r (a + 1)) - x (c.r a)))
    (hU : ∀ t ∈ c.U, LexCell.LexPos3 ⟪F.N t, r⟫ ⟪F.N t, u⟫ ⟪F.N t, v⟫)
    (hD : ∀ t ∉ c.U, LexCell.LexPos3 (-⟪F.N t, r⟫) (-⟪F.N t, u⟫) (-⟪F.N t, v⟫)) (ρ : ℝ)
    (hE : ∀ j : ZMod c.k, j ≠ a → j ≠ a + 1 → j ≠ cc →
      LexCell.LexPos3 (ρ * (baseDet (fun i => x (c.r i)) a cc u - baseDet (fun i => x (c.r i)) a j u))
          (ρ * (baseDet (fun i => x (c.r i)) a cc v - baseDet (fun i => x (c.r i)) a j v)) 0 ∧
        LexCell.LexPos3 (ρ * (baseDet (fun i => x (c.r i)) a cc u + baseDet (fun i => x (c.r i)) a j u))
          (ρ * (baseDet (fun i => x (c.r i)) a cc v + baseDet (fun i => x (c.r i)) a j v)) 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hlo : ∀ j : ZMod c.k, (j - a - 1).val < (cc - a - 1).val →
      LexCell.LexPos3 (σ * ⟪x (c.r cc) - x (c.r j), r⟫) (σ * ⟪x (c.r cc) - x (c.r j), u⟫)
        (σ * ⟪x (c.r cc) - x (c.r j), v⟫))
    (hhi : ∀ j : ZMod c.k, (cc - a - 1).val < (j - a - 1).val →
      LexCell.LexPos3 (σ * ⟪x (c.r j) - x (c.r cc), r⟫) (σ * ⟪x (c.r j) - x (c.r cc), u⟫)
        (σ * ⟪x (c.r j) - x (c.r cc), v⟫)) :
    Gen.SplitAny F := by
  set W : ℝ → ℝ³ := fun η => r + η • u + η ^ 2 • v with hW
  have ei : ∀ (y : ℝ³) (η : ℝ), ⟪y, W η⟫ = ⟪y, r⟫ + η * ⟪y, u⟫ + η ^ 2 * ⟪y, v⟫ := fun y η => by
    simp only [hW, inner_add_right, real_inner_smul_right]
  have ed : ∀ (p q : ℝ³) (η : ℝ), Split.det3 p q (W η) =
      Split.det3 p q r + η * Split.det3 p q u + η ^ 2 * Split.det3 p q v := fun p q η => by
    simp only [hW, Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have er : ∀ p : ℝ³, Split.det3 p (x (c.r (a + 1)) - x (c.r a)) r = 0 := fun p => by
    rw [hr]; simp only [Split.det3, PiLp.smul_apply, smul_eq_mul]; ring
  have hcell : ∀ᶠ η in 𝓝[>] (0 : ℝ), CellAt F c.U (univ \ c.U) (W η) := by
    have hall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t : Fin 9,
        (t ∈ c.U → 0 < ⟪F.N t, W η⟫) ∧ (t ∉ c.U → ⟪F.N t, W η⟫ < 0) := by
      rw [Filter.eventually_all]; intro t
      by_cases ht : t ∈ c.U
      · filter_upwards [LexCell.ev_lexPos3 (hU t ht)] with η hη
        exact ⟨fun _ => by rw [ei]; linarith, fun h => absurd ht h⟩
      · filter_upwards [LexCell.ev_lexPos3 (hD t ht)] with η hη
        exact ⟨fun h => absurd h ht, fun _ => by rw [ei]; linarith⟩
    filter_upwards [hall] with η hη
    exact ⟨fun t ht => (hη t).1 ht, fun t ht => (hη t).2 (Finset.mem_sdiff.1 ht).2⟩
  have hdet : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j : ZMod c.k, j ≠ a → j ≠ a + 1 → j ≠ cc →
      |Split.det3 (x (c.r j) - x (c.r a)) (x (c.r (a + 1)) - x (c.r a)) (W η)| <
        |Split.det3 (x (c.r cc) - x (c.r a)) (x (c.r (a + 1)) - x (c.r a)) (W η)| := by
    rw [Filter.eventually_all]; intro j
    by_cases hj : j ≠ a ∧ j ≠ a + 1 ∧ j ≠ cc
    · obtain ⟨e1, e2⟩ := hE j hj.1 hj.2.1 hj.2.2
      filter_upwards [LexCell.ev_lexPos3 e1, LexCell.ev_lexPos3 e2, self_mem_nhdsWithin] with η k1 k2 (hη : 0 < η)
      intro _ _ _
      rw [ed, ed, er, er]
      simp only [baseDet] at k1 k2
      have e : ∀ A B : ℝ, (0 : ℝ) + η * A + η ^ 2 * B = η * (A + η * B) := fun A B => by ring
      rw [e, e, abs_mul, abs_mul, abs_of_pos hη]
      refine mul_lt_mul_of_pos_left (abs_lt_abs_of_rho (ρ := ρ) ?_ ?_) hη
      · nlinarith
      · nlinarith
    · exact Filter.Eventually.of_forall fun η e1 e2 e3 => absurd ⟨e1, e2, e3⟩ hj
  have hl : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j : ZMod c.k, (j - a - 1).val < (cc - a - 1).val →
      σ * (⟪x (c.r j), W η⟫ - ⟪x (c.r cc), W η⟫) < 0 := by
    rw [Filter.eventually_all]; intro j
    by_cases hj : (j - a - 1).val < (cc - a - 1).val
    · filter_upwards [LexCell.ev_lexPos3 (hlo j hj)] with η hη
      intro _
      have e := ei (x (c.r cc) - x (c.r j)) η
      rw [inner_sub_left] at e
      have e2 : σ * (⟪x (c.r cc), W η⟫ - ⟪x (c.r j), W η⟫) = σ * ⟪x (c.r cc) - x (c.r j), r⟫ +
          η * (σ * ⟪x (c.r cc) - x (c.r j), u⟫) + η ^ 2 * (σ * ⟪x (c.r cc) - x (c.r j), v⟫) := by rw [e]; ring
      linarith
    · exact Filter.Eventually.of_forall fun η h => absurd h hj
  have hh : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j : ZMod c.k, (cc - a - 1).val < (j - a - 1).val →
      0 < σ * (⟪x (c.r j), W η⟫ - ⟪x (c.r cc), W η⟫) := by
    rw [Filter.eventually_all]; intro j
    by_cases hj : (cc - a - 1).val < (j - a - 1).val
    · filter_upwards [LexCell.ev_lexPos3 (hhi j hj)] with η hη
      intro _
      have e := ei (x (c.r j) - x (c.r cc)) η
      rw [inner_sub_left] at e
      have e2 : σ * (⟪x (c.r j), W η⟫ - ⟪x (c.r cc), W η⟫) = σ * ⟪x (c.r j) - x (c.r cc), r⟫ +
          η * (σ * ⟪x (c.r j) - x (c.r cc), u⟫) + η ^ 2 * (σ * ⟪x (c.r j) - x (c.r cc), v⟫) := by rw [e]; ring
      linarith
    · exact Filter.Eventually.of_forall fun η h => absurd h hj
  obtain ⟨η, hc, hd, hlη, hhη⟩ := (hcell.and (hdet.and (hl.and hh))).exists
  exact splitAny_of_cellApex F c hc ⟨a, cc, h1, h2, hd, σ, hσ, hlη, hhη⟩

/-- The rim `0 1 6 2 3 5` of the end-on view of `DwRA45` (`⟪x 3 - x 0, x 2 - x 6⟫ > 0`). -/
def rimEOS : ZMod 6 → Fin 7 := ![0, 1, 6, 2, 3, 5]

/-- The mirror rim `0 1 2 6 3 4`. -/
def rimEOSs : ZMod 6 → Fin 7 := ![0, 1, 2, 6, 3, 4]

/-- Cell of the end-on view: rim `0 1 6 2 3 5`, up `016 0345 046 236 346`. -/
def cellEOS : Cell24 where
  k := 6
  hk := by norm_num
  r := rimEOS
  U := {1, 3, 4, 7, 8}
  inj := by unfold rimEOS; cell24_rim_inj
  cyc := by decide

/-- Cell of the mirror end-on view: rim `0 1 2 6 3 4`, up `012 025 0345 235 236`. -/
def cellEOSs : Cell24 where
  k := 6
  hk := by norm_num
  r := rimEOSs
  U := {0, 2, 3, 6, 7}
  inj := by unfold rimEOSs; cell24_rim_inj
  cyc := by decide

end Minimality.T24.Cell

namespace Minimality.T24.OSpec

open Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-- The level-2 vector of the end-on view: horizontal, perpendicular to the bottom edge `26`. -/
noncomputable def dwY (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 2 - x 6, x 2 - x 6⟫ • (x 2 - x 1) - ⟪x 2 - x 1, x 2 - x 6⟫ • (x 2 - x 6)

theorem dw9_nY (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, dwY x⟫ = ⟪x 2 - x 6, x 2 - x 6⟫ * (F.f t (x 2) - F.f t (x 1)) -
      ⟪x 2 - x 1, x 2 - x 6⟫ * (F.f t (x 2) - F.f t (x 6)) := by
  rw [dwY, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub t 2 1, F.inner_sub t 2 6]

/-- The determinant in an oblique frame `(g0, g2, g6)`. -/
theorem det3_obl (g0 g2 g6 : ℝ³) (a0 a2 a6 b0 b2 b6 c0 c2 c6 : ℝ) :
    Split.det3 (a0 • g0 + a2 • g2 + a6 • g6) (b0 • g0 + b2 • g2 + b6 • g6) (c0 • g0 + c2 • g2 + c6 • g6) =
      (a0 * (b2 * c6 - b6 * c2) - a2 * (b0 * c6 - b6 * c0) + a6 * (b0 * c2 - b2 * c0)) * Split.det3 g0 g2 g6 := by
  simp only [Split.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **`σ ≠ 0` on the double wall with `τ = 0`**: otherwise `x 0 - x 1 = x 4 - x 6` and `x 4` lies on `016`. -/
theorem dw9_sigma_ne (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h46 : DwV46 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) : ⟪x 0 - x 1, x 6 - x 1⟫ ≠ 0 := by
  intro hσ
  have e := dw3_e F hw4
  set D : ℝ³ := (x 4 - x 6) - (x 0 - x 1) with hD
  have hDv : D = oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [hD, show x 4 - x 6 - (x 0 - x 1) = (x 4 - x 0) - (x 6 - x 1) by abel, e, sub_smul, one_smul]; abel
  have p2 : ⟪D, x 2 - x 1⟫ = 0 := by
    have h1 := h46.1
    have h2 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0 := by
      rw [show x 2 - x 1 = (x 2 - x 6) + (x 6 - x 1) by abel, inner_add_right, hτ, hσ]; ring
    rw [hD, inner_sub_left, h2, show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, h1]; ring
  have p6 : ⟪D, x 6 - x 1⟫ = 0 := by
    rw [hD, inner_sub_left, hσ, show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, h46.2]; ring
  have hz : D = 0 := dw6_zero_of_perp hDv p2 p6
  have k := F.inner_sub 1 4 6
  have k2 := F.inner_sub 1 0 1
  rw [show x 4 - x 6 = (x 0 - x 1) + D by rw [hD]; abel, hz, add_zero, k2, F.zero 1 0 (by decide),
    F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at k
  linarith [F.neg 1 4 (by decide)]

set_option maxHeartbeats 2000000 in
/-- **The end-on Split view of `DwRA45`** (`⟪x 3 - x 0, x 2 - x 6⟫ > 0`): levels `(x 6 - x 2, dwY x, x 4 - x 6)`, cell
`cellEOS` (rim `0 1 6 2 3 5`), base edge `6 → 2`, apex `0`.  Needs only the double wall with `x 5 - x 2 = x 4 - x 6`
(`DwV46`, `DwV52`), `τ = 0`, `σ < 0`, the base angles at `2` and `6` and the cone decomposition of `x 3`; the right
angles at `4`, `5` and `s, t < 1` are not used. -/
theorem dw9_split (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x)
    (h52 : DwV52 x) (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫)
    (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ < 0) (hk : 0 < ⟪x 3 - x 0, x 2 - x 6⟫) :
    Gen.SplitAny F := by
  have T := M4.type24OfFac F
  have hE := dw6_rect F hw4 hw5 h46 h52
  have e4 := dw3_e F hw4
  have e5 := dw3_e F hw5
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hQ : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))
  set Δ := Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔd
  have hΔ : Δ ≠ 0 := by
    have h := T.det_ne
    have e : Δ = det24 x := by simp only [hΔd, Split.det3, det24, vol3]; ring
    rwa [e]
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  set Q := ⟪x 2 - x 6, x 2 - x 6⟫ with hQd
  set G := ⟪x 2 - x 1, x 2 - x 6⟫ with hGd
  -- the vectors in the oblique frame `(x 0 - x 1, x 2 - x 1, x 6 - x 1)`
  have R0 : x 0 - x 6 = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have R1 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have R3 : x 3 - x 6 = (1 : ℝ) • (x 0 - x 1) + (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) +
      (s * oblX6 x 4 + t * oblX6 x 5 - 1) • (x 6 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 0) + (x 0 - x 1) - (x 6 - x 1) by abel, hd, e4, e5]; module
  have R5 : x 5 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + (oblX6 x 5 - 1) • (x 6 - x 1) := by
    rw [show x 5 - x 6 = (x 5 - x 0) + (x 0 - x 1) - (x 6 - x 1) by abel, e5]; module
  have Rq : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have Ry : dwY x = (0 : ℝ) • (x 0 - x 1) + (Q - G) • (x 2 - x 1) + G • (x 6 - x 1) := by
    rw [dwY, ← hQd, ← hGd]; module
  have Rv : x 4 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 0) + (x 0 - x 1) - (x 6 - x 1) by abel, e4]; module
  have du : ∀ p : ℝ³, ∀ a0 a2 a6 : ℝ, p = a0 • (x 0 - x 1) + a2 • (x 2 - x 1) + a6 • (x 6 - x 1) →
      Split.det3 p (x 2 - x 6) (dwY x) = a0 * Q * Δ := by
    intro p a0 a2 a6 hp
    rw [hp, Rq, Ry, det3_obl]; ring
  have dv : ∀ p : ℝ³, ∀ a0 a2 a6 : ℝ, p = a0 • (x 0 - x 1) + a2 • (x 2 - x 1) + a6 • (x 6 - x 1) →
      Split.det3 p (x 2 - x 6) (x 4 - x 6) = (a0 * (oblX2 x 4 + oblX6 x 4 - 1) - a2 - a6) * Δ := by
    intro p a0 a2 a6 hp
    rw [hp, Rq, Rv, det3_obl]; ring
  -- facet values
  have f32 : F.f 3 (x 6) = F.f 3 (x 2) := by
    have k := congrArg (fun y => ⟪F.N 3, y⟫) hE
    rw [F.inner_sub 3 5 2, F.inner_sub 3 4 6, F.zero 3 5 (by decide), F.zero 3 4 (by decide)] at k
    linarith
  have f31 : F.f 3 (x 2) = F.f 3 (x 1) := by
    have m := dw8_master F hw4 hE (F.N 3)
    rw [F.inner_sub 3 2 1, F.inner_sub 3 4 0, F.inner_sub 3 5 0, F.zero 3 4 (by decide), F.zero 3 5 (by decide),
      F.zero 3 0 (by decide)] at m
    have hS : 0 < oblX2 x 4 + oblX6 x 4 := by linarith
    have : (oblX2 x 4 + oblX6 x 4) * (F.f 3 (x 2) - F.f 3 (x 1)) = 0 := by rw [m]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have nr : ∀ t' : Fin 9, ⟪F.N t', x 6 - x 2⟫ = F.f t' (x 6) - F.f t' (x 2) := fun t' => F.inner_sub t' 6 2
  have nv : ∀ t' : Fin 9, ⟪F.N t', x 4 - x 6⟫ = F.f t' (x 4) - F.f t' (x 6) := fun t' => F.inner_sub t' 4 6
  have u1 : LexCell.LexPos3 ⟪F.N 1, x 6 - x 2⟫ ⟪F.N 1, dwY x⟫ ⟪F.N 1, x 4 - x 6⟫ := Or.inl (by
    rw [nr, F.zero 1 6 (by decide)]; linarith [F.neg 1 2 (by decide)])
  have u3 : LexCell.LexPos3 ⟪F.N 3, x 6 - x 2⟫ ⟪F.N 3, dwY x⟫ ⟪F.N 3, x 4 - x 6⟫ := Or.inr ⟨by rw [nr, f32]; ring,
    Or.inr ⟨by rw [dw9_nY, ← f31, f32]; ring, by rw [nv, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]⟩⟩
  have u4 : LexCell.LexPos3 ⟪F.N 4, x 6 - x 2⟫ ⟪F.N 4, dwY x⟫ ⟪F.N 4, x 4 - x 6⟫ := Or.inl (by
    rw [nr, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)])
  have u7 : LexCell.LexPos3 ⟪F.N 7, x 6 - x 2⟫ ⟪F.N 7, dwY x⟫ ⟪F.N 7, x 4 - x 6⟫ :=
    Or.inr ⟨by rw [nr, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring, Or.inl (by
      rw [dw9_nY, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]
      nlinarith [F.neg 7 1 (by decide)])⟩
  have u8 : LexCell.LexPos3 ⟪F.N 8, x 6 - x 2⟫ ⟪F.N 8, dwY x⟫ ⟪F.N 8, x 4 - x 6⟫ := Or.inl (by
    rw [nr, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)])
  have d0 : LexCell.LexPos3 (-⟪F.N 0, x 6 - x 2⟫) (-⟪F.N 0, dwY x⟫) (-⟪F.N 0, x 4 - x 6⟫) := Or.inl (by
    rw [nr, F.zero 0 2 (by decide)]; linarith [F.neg 0 6 (by decide)])
  have d2 : LexCell.LexPos3 (-⟪F.N 2, x 6 - x 2⟫) (-⟪F.N 2, dwY x⟫) (-⟪F.N 2, x 4 - x 6⟫) := Or.inl (by
    rw [nr, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)])
  have d5 : LexCell.LexPos3 (-⟪F.N 5, x 6 - x 2⟫) (-⟪F.N 5, dwY x⟫) (-⟪F.N 5, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [nr, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring, Or.inr ⟨by
      rw [dw9_nY, F.zero 5 6 (by decide), F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring, by
      rw [nv, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]⟩⟩
  have d6 : LexCell.LexPos3 (-⟪F.N 6, x 6 - x 2⟫) (-⟪F.N 6, dwY x⟫) (-⟪F.N 6, x 4 - x 6⟫) := Or.inl (by
    rw [nr, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)])
  -- depths
  have i1 : ⟪x 0 - x 1, x 6 - x 2⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hτ, neg_zero]
  have z2 : 0 < ⟪x 0 - x 2, x 6 - x 2⟫ := by
    rw [show x 0 - x 2 = (x 0 - x 1) + (x 1 - x 2) by abel, inner_add_left, i1]; linarith
  have z3 : 0 < ⟪x 0 - x 3, x 6 - x 2⟫ := by
    rw [show x 0 - x 3 = -(x 3 - x 0) by abel, show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_neg]; exact hk
  have p46 : ⟪x 4 - x 6, x 6 - x 2⟫ = 0 := by
    rw [show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel,
      inner_sub_right, h46.1, h46.2]; ring
  have z5 : 0 < ⟪x 0 - x 5, x 6 - x 2⟫ := by
    rw [show x 0 - x 5 = (x 0 - x 2) - (x 5 - x 2) by abel, hE, inner_sub_left, p46]; linarith
  have z6 : 0 < ⟪x 6 - x 0, x 6 - x 2⟫ := by
    rw [show x 6 - x 0 = -(x 1 - x 6) - (x 0 - x 1) by abel, inner_sub_left, inner_neg_left, i1,
      show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right]; linarith
  have z1 : 0 < ⟪x 1 - x 0, dwY x⟫ := by
    have g : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [show x 2 - x 1 = (x 2 - x 6) + (x 6 - x 1) by abel, inner_add_right, hτ, zero_add]
    rw [dwY, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, inner_neg_left, g, hτ, ← hQd]
    nlinarith
  refine splitAny_of_endOnLex F cellEOS (a := 2) (cc := 0) (by decide) (by decide) (r := x 6 - x 2)
    (u := dwY x) (v := x 4 - x 6) (-1) ?_ ?_ ?_ Δ ?_ (σ := 1) (Or.inl rfl) ?_ ?_
  · show x 6 - x 2 = (-1 : ℝ) • (x 2 - x 6)
    rw [neg_one_smul, neg_sub]
  · intro t' ht'
    fin_cases t' <;> simp [cellEOS] at ht' <;> assumption
  · intro t' ht'
    fin_cases t' <;> simp [cellEOS] at ht' <;> assumption
  · intro j h1 h2 h3
    fin_cases j
    · exact absurd rfl h3
    · show LexCell.LexPos3 (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (dwY x) -
          Split.det3 (x 1 - x 6) (x 2 - x 6) (dwY x)))
        (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) - Split.det3 (x 1 - x 6) (x 2 - x 6) (x 4 - x 6))) 0 ∧
        LexCell.LexPos3 (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (dwY x) +
          Split.det3 (x 1 - x 6) (x 2 - x 6) (dwY x)))
        (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) + Split.det3 (x 1 - x 6) (x 2 - x 6) (x 4 - x 6))) 0
      rw [du _ _ _ _ R0, du _ _ _ _ R1]
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
    · show LexCell.LexPos3 (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (dwY x) -
          Split.det3 (x 3 - x 6) (x 2 - x 6) (dwY x)))
        (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) - Split.det3 (x 3 - x 6) (x 2 - x 6) (x 4 - x 6))) 0 ∧
        LexCell.LexPos3 (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (dwY x) +
          Split.det3 (x 3 - x 6) (x 2 - x 6) (dwY x)))
        (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) + Split.det3 (x 3 - x 6) (x 2 - x 6) (x 4 - x 6))) 0
      rw [du _ _ _ _ R0, du _ _ _ _ R3, dv _ _ _ _ R0, dv _ _ _ _ R3]
      refine ⟨Or.inr ⟨by ring, Or.inl ?_⟩, Or.inl (by nlinarith)⟩
      have e : Δ * ((1 * (oblX2 x 4 + oblX6 x 4 - 1) - 0 - -1) * Δ -
          (1 * (oblX2 x 4 + oblX6 x 4 - 1) - (s * oblX2 x 4 + t * oblX2 x 5) - (s * oblX6 x 4 + t * oblX6 x 5 - 1)) * Δ) =
          (s * (oblX2 x 4 + oblX6 x 4) + t * (oblX2 x 5 + oblX6 x 5)) * (Δ * Δ) := by ring
      rw [e]; exact mul_pos (by positivity) hΔ2
    · show LexCell.LexPos3 (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (dwY x) -
          Split.det3 (x 5 - x 6) (x 2 - x 6) (dwY x)))
        (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) - Split.det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6))) 0 ∧
        LexCell.LexPos3 (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (dwY x) +
          Split.det3 (x 5 - x 6) (x 2 - x 6) (dwY x)))
        (Δ * (Split.det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) + Split.det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6))) 0
      rw [du _ _ _ _ R0, du _ _ _ _ R5, dv _ _ _ _ R0, dv _ _ _ _ R5]
      refine ⟨Or.inr ⟨by ring, Or.inl ?_⟩, Or.inl (by nlinarith)⟩
      have e : Δ * ((1 * (oblX2 x 4 + oblX6 x 4 - 1) - 0 - -1) * Δ -
          (1 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX2 x 5 - (oblX6 x 5 - 1)) * Δ) =
          (oblX2 x 5 + oblX6 x 5) * (Δ * Δ) := by ring
      rw [e]; exact mul_pos (by positivity) hΔ2
  · intro j hj
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · show LexCell.LexPos3 (1 * ⟪x 0 - x 2, x 6 - x 2⟫) (1 * ⟪x 0 - x 2, dwY x⟫) (1 * ⟪x 0 - x 2, x 4 - x 6⟫)
      exact Or.inl (by linarith)
    · show LexCell.LexPos3 (1 * ⟪x 0 - x 3, x 6 - x 2⟫) (1 * ⟪x 0 - x 3, dwY x⟫) (1 * ⟪x 0 - x 3, x 4 - x 6⟫)
      exact Or.inl (by linarith)
    · show LexCell.LexPos3 (1 * ⟪x 0 - x 5, x 6 - x 2⟫) (1 * ⟪x 0 - x 5, dwY x⟫) (1 * ⟪x 0 - x 5, x 4 - x 6⟫)
      exact Or.inl (by linarith)
  · intro j hj
    fin_cases j
    · exact absurd hj (by decide)
    · show LexCell.LexPos3 (1 * ⟪x 1 - x 0, x 6 - x 2⟫) (1 * ⟪x 1 - x 0, dwY x⟫) (1 * ⟪x 1 - x 0, x 4 - x 6⟫)
      refine Or.inr ⟨?_, Or.inl (by linarith)⟩
      rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, i1]; ring
    · show LexCell.LexPos3 (1 * ⟪x 6 - x 0, x 6 - x 2⟫) (1 * ⟪x 6 - x 0, dwY x⟫) (1 * ⟪x 6 - x 0, x 4 - x 6⟫)
      exact Or.inl (by linarith)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)

set_option maxHeartbeats 2000000 in
/-- **Mirror of the end-on Split view** (`⟪x 3 - x 0, x 2 - x 6⟫ < 0`): levels `(x 2 - x 6, dwY x, x 4 - x 6)`, cell
`cellEOSs` (rim `0 1 2 6 3 4`), base edge `2 → 6`, apex `0`. -/
theorem dw9_split_sym (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x)
    (h52 : DwV52 x) (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫)
    (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ < 0) (hk : ⟪x 3 - x 0, x 2 - x 6⟫ < 0) :
    Gen.SplitAny F := by
  have T := M4.type24OfFac F
  have hE := dw6_rect F hw4 hw5 h46 h52
  have e4 := dw3_e F hw4
  have e5 := dw3_e F hw5
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hQ : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))
  set Δ := Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔd
  have hΔ : Δ ≠ 0 := by
    have h := T.det_ne
    have e : Δ = det24 x := by simp only [hΔd, Split.det3, det24, vol3]; ring
    rwa [e]
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  set Q := ⟪x 2 - x 6, x 2 - x 6⟫ with hQd
  set G := ⟪x 2 - x 1, x 2 - x 6⟫ with hGd
  -- the vectors in the oblique frame `(x 0 - x 1, x 2 - x 1, x 6 - x 1)`
  have R0 : x 0 - x 2 = (1 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have R1 : x 1 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have R3 : x 3 - x 2 = (1 : ℝ) • (x 0 - x 1) + (s * oblX2 x 4 + t * oblX2 x 5 - 1) • (x 2 - x 1) +
      (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 0) + (x 0 - x 1) - (x 2 - x 1) by abel, hd, e4, e5]; module
  have R4 : x 4 - x 2 = (1 : ℝ) • (x 0 - x 1) + (oblX2 x 4 - 1) • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 2 = (x 4 - x 0) + (x 0 - x 1) - (x 2 - x 1) by abel, e4]; module
  have Rq : x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have Ry : dwY x = (0 : ℝ) • (x 0 - x 1) + (Q - G) • (x 2 - x 1) + G • (x 6 - x 1) := by
    rw [dwY, ← hQd, ← hGd]; module
  have Rv : x 4 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 0) + (x 0 - x 1) - (x 6 - x 1) by abel, e4]; module
  have du : ∀ p : ℝ³, ∀ a0 a2 a6 : ℝ, p = a0 • (x 0 - x 1) + a2 • (x 2 - x 1) + a6 • (x 6 - x 1) →
      Split.det3 p (x 6 - x 2) (dwY x) = -(a0 * Q * Δ) := by
    intro p a0 a2 a6 hp
    rw [hp, Rq, Ry, det3_obl]; ring
  have dv : ∀ p : ℝ³, ∀ a0 a2 a6 : ℝ, p = a0 • (x 0 - x 1) + a2 • (x 2 - x 1) + a6 • (x 6 - x 1) →
      Split.det3 p (x 6 - x 2) (x 4 - x 6) = (-(a0 * (oblX2 x 4 + oblX6 x 4 - 1)) + a2 + a6) * Δ := by
    intro p a0 a2 a6 hp
    rw [hp, Rq, Rv, det3_obl]; ring
  -- facet values
  have f32 : F.f 3 (x 6) = F.f 3 (x 2) := by
    have k := congrArg (fun y => ⟪F.N 3, y⟫) hE
    rw [F.inner_sub 3 5 2, F.inner_sub 3 4 6, F.zero 3 5 (by decide), F.zero 3 4 (by decide)] at k
    linarith
  have f31 : F.f 3 (x 2) = F.f 3 (x 1) := by
    have m := dw8_master F hw4 hE (F.N 3)
    rw [F.inner_sub 3 2 1, F.inner_sub 3 4 0, F.inner_sub 3 5 0, F.zero 3 4 (by decide), F.zero 3 5 (by decide),
      F.zero 3 0 (by decide)] at m
    have hS : 0 < oblX2 x 4 + oblX6 x 4 := by linarith
    have : (oblX2 x 4 + oblX6 x 4) * (F.f 3 (x 2) - F.f 3 (x 1)) = 0 := by rw [m]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have nr : ∀ t' : Fin 9, ⟪F.N t', x 2 - x 6⟫ = F.f t' (x 2) - F.f t' (x 6) := fun t' => F.inner_sub t' 2 6
  have nv : ∀ t' : Fin 9, ⟪F.N t', x 4 - x 6⟫ = F.f t' (x 4) - F.f t' (x 6) := fun t' => F.inner_sub t' 4 6
  have u0 : LexCell.LexPos3 ⟪F.N 0, x 2 - x 6⟫ ⟪F.N 0, dwY x⟫ ⟪F.N 0, x 4 - x 6⟫ := Or.inl (by
    rw [nr, F.zero 0 2 (by decide)]; linarith [F.neg 0 6 (by decide)])
  have u2 : LexCell.LexPos3 ⟪F.N 2, x 2 - x 6⟫ ⟪F.N 2, dwY x⟫ ⟪F.N 2, x 4 - x 6⟫ := Or.inl (by
    rw [nr, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)])
  have u3 : LexCell.LexPos3 ⟪F.N 3, x 2 - x 6⟫ ⟪F.N 3, dwY x⟫ ⟪F.N 3, x 4 - x 6⟫ := Or.inr ⟨by rw [nr, f32]; ring,
    Or.inr ⟨by rw [dw9_nY, ← f31, f32]; ring, by rw [nv, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]⟩⟩
  have u6 : LexCell.LexPos3 ⟪F.N 6, x 2 - x 6⟫ ⟪F.N 6, dwY x⟫ ⟪F.N 6, x 4 - x 6⟫ := Or.inl (by
    rw [nr, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)])
  have u7 : LexCell.LexPos3 ⟪F.N 7, x 2 - x 6⟫ ⟪F.N 7, dwY x⟫ ⟪F.N 7, x 4 - x 6⟫ :=
    Or.inr ⟨by rw [nr, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring, Or.inl (by
      rw [dw9_nY, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]
      nlinarith [F.neg 7 1 (by decide)])⟩
  have d1 : LexCell.LexPos3 (-⟪F.N 1, x 2 - x 6⟫) (-⟪F.N 1, dwY x⟫) (-⟪F.N 1, x 4 - x 6⟫) := Or.inl (by
    rw [nr, F.zero 1 6 (by decide)]; linarith [F.neg 1 2 (by decide)])
  have d4 : LexCell.LexPos3 (-⟪F.N 4, x 2 - x 6⟫) (-⟪F.N 4, dwY x⟫) (-⟪F.N 4, x 4 - x 6⟫) := Or.inl (by
    rw [nr, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)])
  have d5 : LexCell.LexPos3 (-⟪F.N 5, x 2 - x 6⟫) (-⟪F.N 5, dwY x⟫) (-⟪F.N 5, x 4 - x 6⟫) :=
    Or.inr ⟨by rw [nr, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring, Or.inr ⟨by
      rw [dw9_nY, F.zero 5 6 (by decide), F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring, by
      rw [nv, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]⟩⟩
  have d8 : LexCell.LexPos3 (-⟪F.N 8, x 2 - x 6⟫) (-⟪F.N 8, dwY x⟫) (-⟪F.N 8, x 4 - x 6⟫) := Or.inl (by
    rw [nr, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)])
  -- depths
  have i1 : ⟪x 1 - x 0, x 2 - x 6⟫ = 0 := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, hτ, neg_zero]
  have z6 : 0 < ⟪x 0 - x 6, x 2 - x 6⟫ := by
    rw [show x 0 - x 6 = (x 0 - x 1) + (x 1 - x 6) by abel, inner_add_left, hτ]; linarith
  have z3 : 0 < ⟪x 0 - x 3, x 2 - x 6⟫ := by
    rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_left]; linarith
  have p46 : ⟪x 4 - x 6, x 2 - x 6⟫ = 0 := by
    rw [show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel,
      inner_sub_right, h46.1, h46.2]; ring
  have z4 : 0 < ⟪x 0 - x 4, x 2 - x 6⟫ := by
    rw [show x 0 - x 4 = (x 0 - x 6) - (x 4 - x 6) by abel, inner_sub_left, p46]; linarith
  have z2 : 0 < ⟪x 2 - x 0, x 2 - x 6⟫ := by
    rw [show x 2 - x 0 = (x 1 - x 0) - (x 1 - x 2) by abel, inner_sub_left, i1,
      show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_right]; linarith
  have z1 : 0 < ⟪x 1 - x 0, dwY x⟫ := by
    have g : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [show x 2 - x 1 = (x 2 - x 6) + (x 6 - x 1) by abel, inner_add_right, hτ, zero_add]
    rw [dwY, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, inner_neg_left, g, hτ, ← hQd]
    nlinarith
  refine splitAny_of_endOnLex F cellEOSs (a := 2) (cc := 0) (by decide) (by decide) (r := x 2 - x 6)
    (u := dwY x) (v := x 4 - x 6) (-1) ?_ ?_ ?_ (-Δ) ?_ (σ := 1) (Or.inl rfl) ?_ ?_
  · show x 2 - x 6 = (-1 : ℝ) • (x 6 - x 2)
    rw [neg_one_smul, neg_sub]
  · intro t' ht'
    fin_cases t' <;> simp [cellEOSs] at ht' <;> assumption
  · intro t' ht'
    fin_cases t' <;> simp [cellEOSs] at ht' <;> assumption
  · intro j h1 h2 h3
    fin_cases j
    · exact absurd rfl h3
    · show LexCell.LexPos3 (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (dwY x) -
          Split.det3 (x 1 - x 2) (x 6 - x 2) (dwY x)))
        (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (x 4 - x 6) - Split.det3 (x 1 - x 2) (x 6 - x 2) (x 4 - x 6))) 0 ∧
        LexCell.LexPos3 (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (dwY x) +
          Split.det3 (x 1 - x 2) (x 6 - x 2) (dwY x)))
        (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (x 4 - x 6) + Split.det3 (x 1 - x 2) (x 6 - x 2) (x 4 - x 6))) 0
      rw [du _ _ _ _ R0, du _ _ _ _ R1]
      exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
    · show LexCell.LexPos3 (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (dwY x) -
          Split.det3 (x 3 - x 2) (x 6 - x 2) (dwY x)))
        (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (x 4 - x 6) - Split.det3 (x 3 - x 2) (x 6 - x 2) (x 4 - x 6))) 0 ∧
        LexCell.LexPos3 (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (dwY x) +
          Split.det3 (x 3 - x 2) (x 6 - x 2) (dwY x)))
        (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (x 4 - x 6) + Split.det3 (x 3 - x 2) (x 6 - x 2) (x 4 - x 6))) 0
      rw [du _ _ _ _ R0, du _ _ _ _ R3, dv _ _ _ _ R0, dv _ _ _ _ R3]
      refine ⟨Or.inr ⟨by ring, Or.inl ?_⟩, Or.inl (by nlinarith)⟩
      have e : -Δ * ((-(1 * (oblX2 x 4 + oblX6 x 4 - 1)) + -1 + 0) * Δ -
          (-(1 * (oblX2 x 4 + oblX6 x 4 - 1)) + (s * oblX2 x 4 + t * oblX2 x 5 - 1) + (s * oblX6 x 4 + t * oblX6 x 5)) * Δ) =
          (s * (oblX2 x 4 + oblX6 x 4) + t * (oblX2 x 5 + oblX6 x 5)) * (Δ * Δ) := by ring
      rw [e]; exact mul_pos (by positivity) hΔ2
    · show LexCell.LexPos3 (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (dwY x) -
          Split.det3 (x 4 - x 2) (x 6 - x 2) (dwY x)))
        (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (x 4 - x 6) - Split.det3 (x 4 - x 2) (x 6 - x 2) (x 4 - x 6))) 0 ∧
        LexCell.LexPos3 (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (dwY x) +
          Split.det3 (x 4 - x 2) (x 6 - x 2) (dwY x)))
        (-Δ * (Split.det3 (x 0 - x 2) (x 6 - x 2) (x 4 - x 6) + Split.det3 (x 4 - x 2) (x 6 - x 2) (x 4 - x 6))) 0
      rw [du _ _ _ _ R0, du _ _ _ _ R4, dv _ _ _ _ R0, dv _ _ _ _ R4]
      refine ⟨Or.inr ⟨by ring, Or.inl ?_⟩, Or.inl (by nlinarith)⟩
      have e : -Δ * ((-(1 * (oblX2 x 4 + oblX6 x 4 - 1)) + -1 + 0) * Δ -
          (-(1 * (oblX2 x 4 + oblX6 x 4 - 1)) + (oblX2 x 4 - 1) + oblX6 x 4) * Δ) =
          (oblX2 x 4 + oblX6 x 4) * (Δ * Δ) := by ring
      rw [e]; exact mul_pos (by positivity) hΔ2
  · intro j hj
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · show LexCell.LexPos3 (1 * ⟪x 0 - x 6, x 2 - x 6⟫) (1 * ⟪x 0 - x 6, dwY x⟫) (1 * ⟪x 0 - x 6, x 4 - x 6⟫)
      exact Or.inl (by linarith)
    · show LexCell.LexPos3 (1 * ⟪x 0 - x 3, x 2 - x 6⟫) (1 * ⟪x 0 - x 3, dwY x⟫) (1 * ⟪x 0 - x 3, x 4 - x 6⟫)
      exact Or.inl (by linarith)
    · show LexCell.LexPos3 (1 * ⟪x 0 - x 4, x 2 - x 6⟫) (1 * ⟪x 0 - x 4, dwY x⟫) (1 * ⟪x 0 - x 4, x 4 - x 6⟫)
      exact Or.inl (by linarith)
  · intro j hj
    fin_cases j
    · exact absurd hj (by decide)
    · show LexCell.LexPos3 (1 * ⟪x 1 - x 0, x 2 - x 6⟫) (1 * ⟪x 1 - x 0, dwY x⟫) (1 * ⟪x 1 - x 0, x 4 - x 6⟫)
      exact Or.inr ⟨by rw [i1]; ring, Or.inl (by linarith)⟩
    · show LexCell.LexPos3 (1 * ⟪x 2 - x 0, x 2 - x 6⟫) (1 * ⟪x 2 - x 0, dwY x⟫) (1 * ⟪x 2 - x 0, x 4 - x 6⟫)
      exact Or.inl (by linarith)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)

/-! ### The split of `DwRA45` and the residue -/

/-- **`DwRA45` off the mirror stratum is Split**: on the double-wall corner `DwRA45` (with `τ = 0`, `σ ≤ 0` and the
frame signs) either `Gen.SplitAny F` or `⟪x 3 - x 0, x 2 - x 6⟫ = 0`. -/
theorem dw9_ra45 (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hS : DwSpec x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (hR : DwRA45 x) :
    Gen.SplitAny F ∨ ⟪x 3 - x 0, x 2 - x 6⟫ = 0 := by
  obtain ⟨a6, a2⟩ := dw4_angles F hw4 hw5 hS
  obtain ⟨h46, h52, -, -⟩ := hR
  have hσ' : ⟪x 0 - x 1, x 6 - x 1⟫ < 0 := lt_of_le_of_ne hσ (dw9_sigma_ne F hw4 h46 hτ)
  rcases lt_trichotomy ⟪x 3 - x 0, x 2 - x 6⟫ 0 with hk | hk | hk
  · exact Or.inl (dw9_split_sym F hw4 hw5 hs ht hd h46 h52 hτ a6 a2 hσ' hk)
  · exact Or.inr hk
  · exact Or.inl (dw9_split F hw4 hw5 hs ht hd h46 h52 hτ a6 a2 hσ' hk)

/-- What the end-on Split view leaves of `DwRA45G`: its mirror stratum `⟪x 3 - x 0, x 2 - x 6⟫ = 0` (sampled:
Edge-Plane only). -/
def DwRA45M (F : S0xFac 9 s0x_S24 x) : Prop := DwRA45G F ∧ ⟪x 3 - x 0, x 2 - x 6⟫ = 0

/-- **`DwRA45G` splits**: Split, or the mirror stratum `DwRA45M`. -/
theorem dw9_ra45G (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hS : DwSpec x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hσ : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (hR : DwRA45G F) :
    Gen.SplitAny F ∨ DwRA45M F :=
  (dw9_ra45 F hw4 hw5 hs ht hd hS hτ hσ hR.1.1).imp id fun h => ⟨hR, h⟩

/-- `Q45ResWQX` with its double-wall piece inside `DwRA45M`. -/
def Q45ResWQY (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWQX F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45M F)

/-- [OPEN] **The special piece with the double wall reduced to the mirror stratum `DwRA45M`, Rupert form**:
`OpenSpecialQX` with `Q45ResWQY` in place of `Q45ResWQX` (equivalent: `openSpecialQY_iff_QX`). -/
def OpenSpecialQY : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWQY F → HoleFull x F → IsRupert (univ.image x)

/-- The double-wall piece of `Q45ResWQX` on the hole lies in `DwRA45M` (`dw9_ra45G`; the hole has no Split leaf). -/
theorem dwRA45M_of_resQX {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWQX F) (hF : HoleFull x F)
    (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) : DwRA45M F := by
  obtain ⟨⟨⟨⟨⟨⟨hP, hQ⟩, hT⟩, hU⟩, -⟩, -⟩, hG⟩ := hr
  obtain ⟨hS, -⟩ := hQ hw4 hw5
  obtain ⟨s, t, hs, ht, -, hd, -⟩ := hP
  rcases dw9_ra45G F hw4 hw5 hs ht hd hS (hT hw4 hw5) (hU hw4 hw5).1 (hG hw4 hw5) with hL | h
  · exact (hF.1.2.2.2.2.1 hL).elim
  · exact h

/-- **On the hole, `Q45ResWQX ⊆ Q45ResWQY`**. -/
theorem q45ResWQY_of_QX {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWQX F) (hF : HoleFull x F) : Q45ResWQY F :=
  ⟨hr, dwRA45M_of_resQX hr hF⟩

/-- [PROVED] `OpenSpecialQY ↔ OpenSpecialQX` (`q45ResWQY_of_QX`). -/
theorem openSpecialQY_iff_QX : OpenSpecialQY ↔ OpenSpecialQX :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWQY_of_QX hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialQY ↔ OpenSpecialQV`. -/
theorem openSpecialQY_iff_QV : OpenSpecialQY ↔ OpenSpecialQV :=
  openSpecialQY_iff_QX.trans openSpecialQX_iff_QV

/-- [PROVED] Generic + special (double wall reduced to `DwRA45M`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_QY (h1 : OpenOB1) (h2 : OpenSpecialQY) : Open24Rupert :=
  open24Rupert_of_split_QX h1 (openSpecialQY_iff_QX.1 h2)

/-- `Q45ResWR2X` with the double-wall piece inside `DwRA45M`. -/
def Q45ResWR2Y (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2X F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45M F)

/-- [OPEN] **The off-`OB1` Prop after OSPEC24, 25, 26, 32, 36 and 37**: `OpenSpecialR2X` with `Q45ResWR2Y` in place
of `Q45ResWR2X` (equivalent: `openSpecialR2Y_iff_R2X`). -/
def OpenSpecialR2Y : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR2Y F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR2Y ↔ OpenSpecialR2X` (`dwRA45M_of_resQX` on the `Q45ResWQX` part). -/
theorem openSpecialR2Y_iff_R2X : OpenSpecialR2Y ↔ OpenSpecialR2X :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4
        ⟨hr, dwRA45M_of_resQX ⟨⟨⟨⟨hr.1.1.1.1.1, hr.1.1.1.2⟩, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩ hF⟩ hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR2Y → OpenSpecialQY`. -/
theorem openSpecialQY_of_R2Y (h : OpenSpecialR2Y) : OpenSpecialQY :=
  openSpecialQY_iff_QX.2 (openSpecialQX_of_R2X (openSpecialR2Y_iff_R2X.1 h))

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] `CellCoverEmpty L` and `OSpec.OpenSpecialQY` give `Stmt.Open24Rupert` (OSPEC37). -/
theorem open24Rupert_of_cellCoverEmpty_QY {L : List Cell24} (hN : CellCoverEmpty L) (hS : OSpec.OpenSpecialQY) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QX hN (OSpec.openSpecialQY_iff_QX.1 hS)

/-- [PROVED] Headline chain with `cells28` after OSPEC37. -/
theorem open24Rupert_of_cellCoverEmpty28_QY (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialQY) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QY hN hS

/-- [PROVED] The `E` cell chain with `OSpec.OpenSpecialQY`. -/
theorem open24Rupert_of_cellCoverEmptyE28_QY (hN : CellCoverEmptyE cells28) (hS : OSpec.OpenSpecialQY) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE28_QX hN (OSpec.openSpecialQY_iff_QX.1 hS)

/-- [PROVED] The `EP` cell chain with `OSpec.OpenSpecialQY`. -/
theorem open24Rupert_of_cellCoverEmptyEP28_QY (hN : CellCoverEmptyEP cells28) (hS : OSpec.OpenSpecialQY) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyEP28_QX hN (OSpec.openSpecialQY_iff_QX.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialQY`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_QY (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialQY) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_QX hN (OSpec.openSpecialQY_iff_QX.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialQY`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_QY (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialQY) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_QX hN (OSpec.openSpecialQY_iff_QX.1 hS)

/-- [PROVED] Headline chain with the combined off-`OB1` Prop (OSPEC24 + 25 + 26 + 32 + 36 + 37). -/
theorem open24Rupert_of_cellCoverEmpty28_R2Y (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR2Y) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R2X hN (OSpec.openSpecialR2Y_iff_R2X.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR2Y`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R2Y (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR2Y) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R2X hN (OSpec.openSpecialR2Y_iff_R2X.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR2Y`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R2Y (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR2Y) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R2X hN (OSpec.openSpecialR2Y_iff_R2X.1 hS)

end Minimality.T24.Cell
