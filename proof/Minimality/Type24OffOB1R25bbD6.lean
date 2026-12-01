module

public import Minimality.Type24OffOB1R25bbB57
public import Minimality.Type24OffOB1All11

/-!
# Type 24 off-`OB1`, R25bb: dictionary D6 (depth comparisons equal facet signs)

nopert229 notes/CONSULT-R25BB-EXHAUST-REPLY.md, section 1, D6.  Facet indices are those of `s0x_S24`
(0 = 012, 1 = 016, 2 = 025, 3 = 0345, 4 = 046, 5 = 126, 6 = 235, 7 = 236, 8 = 346), the same as the consultant's.
`F.N t` is the outward normal of facet `t` (`F.f t` is negative off the facet).

On R25bb (the six equations `h4 h5 hra hb he hr5`), for every direction `u`, with `z i = ⟪x i, u⟫` and `p k = ⟪F.N k, u⟫`:
* `z4 - z0` has the sign of `p 8`, `z4 - z3` that of `p 4`, `z5 - z0` that of `p 6`, `z5 - z3` that of `p 2`;
* `z6 - z4` and `z2 - z5` have the sign of `- p 3`.

Already in the tree: `r25bbl_base` gives the `N2`, `N6`, `N8` identities (and `x 2 - x 5 = (1 + r) • (x 6 - x 4)`).  New here: the `N4` and `N3`
identities (`r25bbd6_N4_N3`, needing only `h4 h5 hra`) and the sign statements.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `a` and `b` have the same sign (hence `a = 0 ↔ b = 0`). -/
def SameSign (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

theorem SameSign.eq_zero_iff {a b : ℝ} (h : SameSign a b) : a = 0 ↔ b = 0 := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro ha
    by_contra hb
    rcases lt_or_gt_of_ne hb with hb | hb
    · exact absurd (h2.2 hb) (by linarith)
    · exact absurd (h1.2 hb) (by linarith)
  · intro hb
    by_contra ha
    rcases lt_or_gt_of_ne ha with ha | ha
    · exact absurd (h2.1 ha) (by linarith)
    · exact absurd (h1.1 ha) (by linarith)

theorem sameSign_of_pos {a b c : ℝ} (hc : 0 < c) (h : a = c * b) : SameSign a b := by
  subst h
  exact ⟨mul_pos_iff_of_pos_left hc, by
    constructor
    · intro h; by_contra hb; push Not at hb; nlinarith [mul_nonneg hc.le hb]
    · intro h; nlinarith⟩

/-- `N4` and `N3` are parallel to base / vertical edges: `N4 = c4 (x4 - x3)`, `N3 = -c3 (x6 - x4)`, `c4, c3 > 0`. -/
theorem r25bbd6_N4_N3 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ∃ c4 c3 : ℝ, 0 < c4 ∧ 0 < c3 ∧ (∀ y, ⟪F.N 4, y⟫ = c4 * ⟪y, x 4 - x 3⟫) ∧
      (∀ y, ⟪F.N 3, y⟫ = -c3 * ⟪y, x 6 - x 4⟫) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  obtain ⟨v1, -⟩ := Minimality.T24.OSpec.offbb_vert F h4 h5
  have o4_06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4, neg_zero]
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ne h)
  obtain ⟨n4, p4⟩ := Minimality.CSLCorner.edge_par F hx 4 3 0 6 4 (by decide) (by decide)
    v1 (by rw [real_inner_comm]; exact hra) o4_06 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n3, p3⟩ := Minimality.CSLCorner.edge_par F hx 4 6 3 0 3 (by decide) (by decide)
    (by rw [real_inner_comm]; exact o4_06) (by rw [real_inner_comm]; exact v1)
    (by rw [real_inner_comm]; exact hra) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c4, hc4, q4⟩ := r25bbl_par_pos n4 (pos 3 4 (by decide)) p4
  obtain ⟨c3, hc3, q3⟩ := r25bbl_par_pos n3 (pos 6 4 (by decide)) p3
  refine ⟨c4, c3, hc4, hc3, fun y => ?_, q3⟩
  rw [q4 y, show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right]; ring

/-- **D6.**  For every direction `u`, with `z i = ⟪x i, u⟫` and `p k = ⟪F.N k, u⟫`: the six depth comparisons have
the sign of the facet pairings. -/
theorem r25bb_D6 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) (u : ℝ³) :
    SameSign (⟪x 4, u⟫ - ⟪x 0, u⟫) ⟪F.N 8, u⟫ ∧ SameSign (⟪x 4, u⟫ - ⟪x 3, u⟫) ⟪F.N 4, u⟫ ∧
    SameSign (⟪x 6, u⟫ - ⟪x 4, u⟫) (-⟪F.N 3, u⟫) ∧ SameSign (⟪x 5, u⟫ - ⟪x 0, u⟫) ⟪F.N 6, u⟫ ∧
    SameSign (⟪x 5, u⟫ - ⟪x 3, u⟫) ⟪F.N 2, u⟫ ∧ SameSign (⟪x 2, u⟫ - ⟪x 5, u⟫) (-⟪F.N 3, u⟫) := by
  obtain ⟨s, t, r, c2, c6, c8, -, -, -, -, hr, e25, hc2, hc6, hc8, q2, q6, q8, -⟩ :=
    r25bbl_base F h4 h5 hra hb he hr5
  obtain ⟨c4, c3, hc4, hc3, q4, q3⟩ := r25bbd6_N4_N3 F h4 h5 hra
  have dd : ∀ a b : Fin 7, ⟪x a, u⟫ - ⟪x b, u⟫ = ⟪u, x a - x b⟫ := fun a b => by
    rw [inner_sub_right, real_inner_comm u (x a), real_inner_comm u (x b)]
  have ssp : ∀ {N d : ℝ³} {c : ℝ}, 0 < c → (∀ y, ⟪N, y⟫ = c * ⟪y, d⟫) → SameSign ⟪u, d⟫ ⟪N, u⟫ :=
    fun {N d c} hc q => sameSign_of_pos (c := 1 / c) (by positivity) (by
      rw [q u, real_inner_comm]; field_simp)
  have ssn : ∀ {N d : ℝ³} {c : ℝ}, 0 < c → (∀ y, ⟪N, y⟫ = -c * ⟪y, d⟫) →
      ∀ k : ℝ, 0 < k → SameSign (k * ⟪u, d⟫) (-⟪N, u⟫) :=
    fun {N d c} hc q k hk => sameSign_of_pos (c := k / c) (by positivity) (by
      rw [q u, real_inner_comm]; field_simp)
  have e25' : ⟪x 2, u⟫ - ⟪x 5, u⟫ = (1 + r) * ⟪u, x 6 - x 4⟫ := by
    rw [dd, e25, real_inner_smul_right]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dd]; exact ssp hc8 q8
  · rw [dd]; exact ssp hc4 q4
  · rw [dd]; have := ssn hc3 q3 1 one_pos; simpa using this
  · rw [dd]; exact ssp hc6 q6
  · rw [dd]; exact ssp hc2 q2
  · rw [e25']; exact ssn hc3 q3 _ hr

end Minimality.T24.OSpec
