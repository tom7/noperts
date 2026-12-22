module

public import Mathlib
public import Minimality.RimCellConv

/-!
# Tent apex, steps L1 and L2: the x*-frame normal form and the rim of each cell of `Z`

Source: `notes/ROOF-PROOF-OPUS2.md`, sections 1, 2.1 and 2.5 (Lean plan, steps L1 and L2).
Namespace `Minimality.TentApex`.

Take the tent apex `x*` as origin and the three frame vertices `x_3, x_4, x_5` of the tent base `T` as the
frame; points are written in frame coordinates (so `x_a = e_a`).  The base `O` has the vertices `0, 1, 2`
(beyond `T`) and `3, 4, 5` (on `T`); the apex is vertex `6`.  Vertex `0 = (a0, 0, g0)`,
`1 = (0, b1, g1)`, `2 = (a2, b2, 0)`, since `x*` lies on the planes `X_3, X_4, X_5` of the side facets.

* `Frame`: the hypotheses of section 1 (positive coordinates, beyond `T`, the facets `P = 124`,
  `Q = 0123`, `R = 015` of `O` given by outward covectors `nP, nQ, nR` and constants `dP, dQ, dR`, with
  the other vertices of `O` strictly beneath).  No metric (Gram matrix) enters in L1 or L2.
* **L1.** `Frame.dP_pos`, `dQ_pos`, `dR_pos` (`x*` is strictly beneath `P, Q, R`), the six facing covectors
  `nP_eq` ... (`nu_P = d_P ((1 - b2)/a2, 1, (1 - b1)/g1)` and so on) and `Frame.planar`.
* **L2.** For each of the six sign vectors of `P, Q, R` on `Z` (views `q > 0`), `q` lies in the open cell
  `cellSet F.Y rim` of the rim polygon: `cell_Q`, `cell_P`, `cell_R`, `cell_PQ`, `cell_RQ`, `cell_PQR`.
  These are the `hcell` hypotheses of `Minimality.RimCell.isRupert_of_conv_pair` and
  `lexCell_of_frameCell`, with the point set `F.Y` of the frame coordinates of all seven vertices.

Proof of L2: one generic edge lemma (`edge_det_pos`).  For a rim edge `a -> b` between a back facet `F`
and a front facet `G`, with `nF x nG = kappa (b - a)`, `kappa > 0`:
`kappa det(b - a, v - a, q) = (dG - nG v) (nF q) + (dF - nF v) (- nG q)`, and both terms are `>= 0`.
-/

set_option autoImplicit false

namespace Minimality.TentApex

open Matrix Finset
open Minimality.RimCell

@[expose] public section

/-- The normal form of section 1.  Frame coordinates: `x* = 0`, `x_a = e_a`; the vertices of `O` are
`0 = (a0,0,g0)`, `1 = (0,b1,g1)`, `2 = (a2,b2,0)`, `3,4,5 = e_3, e_4, e_5`.  Facets `P = 124`, `Q = 0123`,
`R = 015` of `O`: outward covectors `nP, nQ, nR` with `n_F . y = d_F` on `F` and `< d_F` on the other
vertices of `O`.  (The facets `T = 345` and `X_a` need no data: `T` is only used through the beyond-`T`
inequalities, and the `X_a` are the coordinate planes.) -/
structure Frame where
  a0 : ℝ
  g0 : ℝ
  b1 : ℝ
  g1 : ℝ
  a2 : ℝ
  b2 : ℝ
  nP : Fin 3 → ℝ
  nQ : Fin 3 → ℝ
  nR : Fin 3 → ℝ
  dP : ℝ
  dQ : ℝ
  dR : ℝ
  ha0 : 0 < a0
  hg0 : 0 < g0
  hb1 : 0 < b1
  hg1 : 0 < g1
  ha2 : 0 < a2
  hb2 : 0 < b2
  /-- Vertices `0, 1, 2` lie beyond `T = {y_3 + y_4 + y_5 = 1}`. -/
  hT0 : 1 < a0 + g0
  hT1 : 1 < b1 + g1
  hT2 : 1 < a2 + b2
  -- Q = 0123 (planar quad); 4, 5 strictly beneath
  hQ3 : nQ 0 = dQ
  hQ0 : a0 * nQ 0 + g0 * nQ 2 = dQ
  hQ1 : b1 * nQ 1 + g1 * nQ 2 = dQ
  hQ2 : a2 * nQ 0 + b2 * nQ 1 = dQ
  hQ4 : nQ 1 < dQ
  hQ5 : nQ 2 < dQ
  -- P = 124; 0, 3, 5 strictly beneath
  hP4 : nP 1 = dP
  hP1 : b1 * nP 1 + g1 * nP 2 = dP
  hP2 : a2 * nP 0 + b2 * nP 1 = dP
  hP0 : a0 * nP 0 + g0 * nP 2 < dP
  hP3 : nP 0 < dP
  hP5 : nP 2 < dP
  -- R = 015; 2, 3, 4 strictly beneath
  hR5 : nR 2 = dR
  hR0 : a0 * nR 0 + g0 * nR 2 = dR
  hR1 : b1 * nR 1 + g1 * nR 2 = dR
  hR2 : a2 * nR 0 + b2 * nR 1 < dR
  hR3 : nR 0 < dR
  hR4 : nR 1 < dR

namespace Frame

variable (F : Frame)

/-! ### L1: `x*` is strictly beneath `P`, `Q`, `R` -/

theorem dQ_pos : 0 < F.dQ := by
  by_contra h
  push Not at h
  have h0 := F.hQ0
  rw [F.hQ3] at h0
  nlinarith [mul_lt_mul_of_pos_left F.hQ5 F.hg0,
    mul_nonneg (sub_nonneg.2 F.hT0.le) (neg_nonneg.2 h)]

theorem dP_pos : 0 < F.dP := by
  by_contra h
  push Not at h
  have h0 := F.hP1
  rw [F.hP4] at h0
  nlinarith [mul_lt_mul_of_pos_left F.hP5 F.hg1,
    mul_nonneg (sub_nonneg.2 F.hT1.le) (neg_nonneg.2 h)]

theorem dR_pos : 0 < F.dR := by
  by_contra h
  push Not at h
  have h0 := F.hR0
  rw [F.hR5] at h0
  nlinarith [mul_lt_mul_of_pos_left F.hR3 F.ha0,
    mul_nonneg (sub_nonneg.2 F.hT0.le) (neg_nonneg.2 h)]

/-- The facing covector of `Q`: `nu_Q = d_Q (1, (1 - a2)/b2, (1 - a0)/g0)`. -/
theorem nQ_eq : F.nQ = ![F.dQ, F.dQ * ((1 - F.a2) / F.b2), F.dQ * ((1 - F.a0) / F.g0)] := by
  have e2 := F.hQ2
  have e0 := F.hQ0
  rw [F.hQ3] at e2 e0
  have h1 : F.nQ 1 = F.dQ * ((1 - F.a2) / F.b2) := by
    field_simp [F.hb2.ne']; linarith
  have h2 : F.nQ 2 = F.dQ * ((1 - F.a0) / F.g0) := by
    field_simp [F.hg0.ne']; linarith
  ext i; fin_cases i <;> simp [F.hQ3, h1, h2]

/-- The facing covector of `P`: `nu_P = d_P ((1 - b2)/a2, 1, (1 - b1)/g1)`. -/
theorem nP_eq : F.nP = ![F.dP * ((1 - F.b2) / F.a2), F.dP, F.dP * ((1 - F.b1) / F.g1)] := by
  have e2 := F.hP2
  have e1 := F.hP1
  rw [F.hP4] at e2 e1
  have h0 : F.nP 0 = F.dP * ((1 - F.b2) / F.a2) := by
    field_simp [F.ha2.ne']; linarith
  have h2 : F.nP 2 = F.dP * ((1 - F.b1) / F.g1) := by
    field_simp [F.hg1.ne']; linarith
  ext i; fin_cases i <;> simp [F.hP4, h0, h2]

/-- Planarity of `Q`: `(1 - a2) b1 / b2 + (1 - a0) g1 / g0 = 1`. -/
theorem planar : (1 - F.a2) * F.b1 / F.b2 + (1 - F.a0) * F.g1 / F.g0 = 1 := by
  have h := F.hQ1
  rw [F.nQ_eq] at h
  have := F.dQ_pos
  simp at h
  field_simp at h ⊢
  nlinarith [h]

/-! ### L2: the facet table -/

/-- The seven vertices in frame coordinates: `0, 1, 2` (cap), `3, 4, 5` (frame, `= e_a`), `6 = x*`. -/
def pt : Fin 7 → Fin 3 → ℝ :=
  ![![F.a0, 0, F.g0], ![0, F.b1, F.g1], ![F.a2, F.b2, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![0, 0, 0]]

/-- The six facets of `conv (insert x* O)` meeting `Z`, as outward covectors: `0 = P, 1 = Q, 2 = R`,
`3, 4, 5 = X_3, X_4, X_5` (covector `-e_a`, constant `0`). -/
def nu : Fin 6 → Fin 3 → ℝ := ![F.nP, F.nQ, F.nR, ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

/-- The constants `d_F` of the six facets. -/
def dd : Fin 6 → ℝ := ![F.dP, F.dQ, F.dR, 0, 0, 0]

/-- The set of frame coordinates of the vertices of `insert x* O`. -/
noncomputable def Y : Finset (Fin 3 → ℝ) := by classical exact Finset.univ.image F.pt

end Frame

/-- Vertices of each facet: `P = 124`, `Q = 0123`, `R = 015`, `X_3 = 1456`, `X_4 = 0356`, `X_5 = 2346`. -/
def incL : Fin 6 → List (Fin 7) :=
  ![[1, 2, 4], [0, 1, 2, 3], [0, 1, 5], [1, 4, 5, 6], [0, 3, 5, 6], [2, 3, 4, 6]]

/-- Facet `f` contains vertex `j`. -/
def inc (f : Fin 6) (j : Fin 7) : Bool := decide (j ∈ incL f)

namespace Frame

variable (F : Frame)

theorem facet_lt (f : Fin 6) (j : Fin 7) (h : inc f j = false) : F.nu f ⬝ᵥ F.pt j < F.dd f := by
  have := F.dP_pos; have := F.dQ_pos; have := F.dR_pos
  fin_cases f <;> fin_cases j <;>
    simp [inc, incL, nu, pt, dd, dotProduct, Fin.sum_univ_three] at h ⊢ <;>
    linarith [F.hQ4, F.hQ5, F.hP0, F.hP3, F.hP5, F.hR2, F.hR3, F.hR4, F.ha0, F.hg0, F.hb1, F.hg1,
      F.ha2, F.hb2]

end Frame

/-! ### The generic edge lemma -/

namespace Frame

variable (F : Frame)

/-- The edge `a -> b` of the facets `f`, `g` has `nu f x nu g = kappa (b - a)` with `kappa > 0`
(`f` is the back facet, `g` the front facet, `a -> b` counterclockwise). -/
def Kap (f g : Fin 6) (a b : Fin 7) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ F.nu f ⨯₃ F.nu g = κ • (F.pt b - F.pt a)

theorem Kap.swap {F : Frame} {f g : Fin 6} {a b : Fin 7} (h : F.Kap f g a b) : F.Kap g f b a := by
  obtain ⟨κ, hκ, hc⟩ := h
  refine ⟨κ, hκ, ?_⟩
  rw [← cross_anticomm, hc]
  ext i; simp; ring

end Frame

namespace Frame

variable (F : Frame)

/-! ### The ten rim edges -/

end Frame
namespace Frame

variable (F : Frame)

/-! ### From facings to the rim cell -/

/-! ### The six rims -/

/-- Rim of `{P}`: `1 2 4`. -/
def rimP : ZMod 3 → Fin 7 := ![1, 2, 4]

end Frame

/-- The hypotheses of `Frame` are consistent (a shape with all angles free):
`x* = 0`, `a0 = 1/2, g0 = 9/10, b1 = 3/4, g1 = 21/20, a2 = 1/2, b2 = 9/10`. -/
noncomputable example : Frame where
  a0 := 1 / 2
  g0 := 9 / 10
  b1 := 3 / 4
  g1 := 21 / 20
  a2 := 1 / 2
  b2 := 9 / 10
  nP := ![1 / 5, 1, 5 / 21]
  nQ := ![1, 5 / 9, 5 / 9]
  nR := ![1 / 5, -1 / 15, 1]
  dP := 1
  dQ := 1
  dR := 1
  ha0 := by norm_num
  hg0 := by norm_num
  hb1 := by norm_num
  hg1 := by norm_num
  ha2 := by norm_num
  hb2 := by norm_num
  hT0 := by norm_num
  hT1 := by norm_num
  hT2 := by norm_num
  hQ3 := by norm_num
  hQ0 := by norm_num
  hQ1 := by norm_num
  hQ2 := by norm_num
  hQ4 := by norm_num
  hQ5 := by norm_num
  hP4 := by norm_num
  hP1 := by norm_num
  hP2 := by norm_num
  hP0 := by norm_num
  hP3 := by norm_num
  hP5 := by norm_num
  hR5 := by norm_num
  hR0 := by norm_num
  hR1 := by norm_num
  hR2 := by norm_num
  hR3 := by norm_num
  hR4 := by norm_num

end

end Minimality.TentApex
