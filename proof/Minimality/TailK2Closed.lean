module

public import Minimality.TailK2EO

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK2Closed

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.T24.M4 Minimality.TailK2Wire Minimality.T24.Z0
  Minimality.TailRowsE Minimality.TailK2Final Minimality.TailK2EO

/-- `det(U, V, Y k - Y 0)` with `U = Y4 - Y0`, `V = Y5 - Y0`. -/
noncomputable def dA (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y k - Y 0]).det

/-- the new cell ray `g2 = e U - b V` (zero y-component). -/
def gg (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  Y 5 1 • (Y 4 - Y 0) - Y 4 1 • (Y 5 - Y 0)

/-- x-component of `gg`. -/
def gx (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 5 1 * (Y 4 0 - 1) - Y 4 1 * (Y 5 0 - 1)

/-- `Lam` in the frame `Y`. -/
noncomputable def LamY (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det

set_option hygiene false in
macro "dx" : tactic => `(tactic| ((try simp only [dA, gg, LamY]); (try rw [h3]); simp only [gx, Matrix.det_fin_three, Matrix.of_apply,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
  Pi.neg_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]))

theorem ok1 {a b v u w d : Fin 3 → ℝ} (c : ℝ) (h : (Matrix.of ![b - a, v - a, u]).det = c)
    (hc : 0 < c) : RowOK a b v u w d := Or.inl (h ▸ hc)

theorem ok2 {a b v u w d : Fin 3 → ℝ} (c : ℝ) (h0 : (Matrix.of ![b - a, v - a, u]).det = 0)
    (h : -(Matrix.of ![b - a, v - a, w]).det = c) (hc : 0 < c) : RowOK a b v u w d :=
  Or.inr (Or.inl ⟨h0, h ▸ hc⟩)

theorem ok3 {a b v u w d : Fin 3 → ℝ} (c : ℝ) (h0 : (Matrix.of ![b - a, v - a, u]).det = 0)
    (h5 : (Matrix.of ![b - a, v - a, w]).det = 0) (h : (Matrix.of ![b - a, v - a, d]).det = c)
    (hc : 0 < c) : RowOK a b v u w d :=
  Or.inr (Or.inr ⟨h0, h5, h ▸ hc⟩)

/-- the `F (q - b)` rows: `b < q` gives option 1, `b = q` option 2 with `u_k = uk > 0`. -/
theorem ok_split {a b v u w d : Fin 3 → ℝ} (F q bb uk : ℝ) (hF : 0 < F) (hbq : bb ≤ q) (huk : 0 < uk)
    (hu : (Matrix.of ![b - a, v - a, u]).det = F * (q - bb))
    (hw : -(Matrix.of ![b - a, v - a, w]).det = uk) : RowOK a b v u w d := by
  rcases hbq.lt_or_eq with h | h
  · exact Or.inl (by rw [hu]; exact mul_pos hF (sub_pos.2 h))
  · exact Or.inr (Or.inl ⟨by rw [hu, h]; ring, hw ▸ huk⟩)

theorem pos_ets {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t) :
    0 < Y 5 1 * (t - 1) + Y 4 1 * s := by
  have := mul_pos H.p51 (sub_pos.2 ht1); have := mul_pos H.p41 H.hs; linarith

theorem pos_et {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < Y 5 1 * t + Y 4 1 * s := by
  have := mul_pos H.p51 H.ht; have := mul_pos H.p41 H.hs; linarith

theorem id_g {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Y 3 1 + Y 3 2 - 1) * gx Y = -LamY Y + Y 3 0 * dA Y 1 := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  dx; ring

theorem gx_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) 
    (hq1 : 1 < Y 3 1) (hLam : LamY Y < 0) : 0 < gx Y := by
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  have : 0 < (Y 3 1 + Y 3 2 - 1) * gx Y := by
    rw [id_g H]; have h30 : 0 < Y 3 0 * dA Y 1 := mul_pos H.p30 H.a1; linarith
  exact pos_of_mul_pos_right this hW.le

theorem cell_y1' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t)
    (hq1 : 1 < Y 3 1) (hbq : Y 4 1 ≤ Y 3 1) (hLam : LamY Y < 0) :
    ∀ᶠ M : ℝ in atTop, (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y1 Y)) ∧
      (M • gg Y - (-(Y 4 - Y 0))) ∈ closure (cellSet (Finset.univ.image Y) (y1 Y)) := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine cell_ev (d := Y 0 - Y 1) ?_
  intro i v hv h1 h2
  rcases Finset.mem_image.mp hv with ⟨w', _, rfl⟩
  rcases zq4 i with rfl | rfl | rfl | rfl <;> rcases fc7 w' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try first | exact absurd rfl h1 | exact absurd rfl h2
  · show RowOK (Y 0) (Y 5) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (Y 5 1 * dA Y 1) (by dx; ring) (mul_pos H.p51 H.a1)
  · show RowOK (Y 0) (Y 5) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (Y 5 1 * dA Y 2) (by dx; ring) (mul_pos H.p51 H.a2)
  · show RowOK (Y 0) (Y 5) (Y 3) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok3 (s * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos H.hs H.a1)
  · show RowOK (Y 0) (Y 5) (Y 4) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok3 (1 * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos one_pos H.a1)
  · show RowOK (Y 0) (Y 5) (Y 6) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (Y 5 1 * dA Y 6) (by dx; ring) (mul_pos H.p51 H.a6)
  · show RowOK (Y 5) (Y 3) (Y 0) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok3 (s * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos H.hs H.a1)
  · show RowOK (Y 5) (Y 3) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 1 * (Y 5 1 * (t - 1) + Y 4 1 * s)) (by dx; ring) (mul_pos H.a1 (pos_ets H ht1))
  · show RowOK (Y 5) (Y 3) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 2 * (Y 5 1 * (t - 1) + Y 4 1 * s)) (by dx; ring) (mul_pos H.a2 (pos_ets H ht1))
  · show RowOK (Y 5) (Y 3) (Y 4) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok3 ((s + t - 1) * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos H.hst H.a1)
  · show RowOK (Y 5) (Y 3) (Y 6) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 6 * (Y 5 1 * (t - 1) + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_ets H ht1))
  · show RowOK (Y 3) (Y 6) (Y 0) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 6 * (Y 5 1 * t + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_et H))
  · show RowOK (Y 3) (Y 6) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (Y 3 1 * (gx Y)) (by dx; ring) (mul_pos H.p31 (gx_pos H hq1 hLam))
  · show RowOK (Y 3) (Y 6) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (-LamY Y) (by dx; ring) (neg_pos.2 hLam)
  · show RowOK (Y 3) (Y 6) (Y 4) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok_split (dA Y 6) (Y 3 1) (Y 4 1) (t * dA Y 6) H.a6 hbq (mul_pos H.ht H.a6) (by dx; ring) (by dx; ring)
  · show RowOK (Y 3) (Y 6) (Y 5) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 6 * (Y 5 1 * (t - 1) + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_ets H ht1))
  · show RowOK (Y 6) (Y 0) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok2 (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det) (by dx; ring) (by dx; ring) (neg_pos.2 H.b1)
  · show RowOK (Y 6) (Y 0) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 6) (by dx; ring) (H.a6)
  · show RowOK (Y 6) (Y 0) (Y 3) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (dA Y 6 * (Y 5 1 * t + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_et H))
  · show RowOK (Y 6) (Y 0) (Y 4) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (Y 4 1 * dA Y 6) (by dx; ring) (mul_pos H.p41 H.a6)
  · show RowOK (Y 6) (Y 0) (Y 5) (gg Y) (-(Y 4 - Y 0)) (Y 0 - Y 1)
    exact ok1 (Y 5 1 * dA Y 6) (by dx; ring) (mul_pos H.p51 H.a6)

theorem cell_y2' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t)
    (hq1 : 1 < Y 3 1) (hbq : Y 4 1 ≤ Y 3 1) (hLam : LamY Y < 0) :
    ∀ᶠ M : ℝ in atTop, (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2 Y)) ∧
      (M • gg Y - (-(Y 4 - Y 0))) ∈ closure (cellSet (Finset.univ.image Y) (y2 Y)) := by
  have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
  refine cell_ev (d := Y 1 - Y 0) ?_
  intro i v hv h1 h2
  rcases Finset.mem_image.mp hv with ⟨w', _, rfl⟩
  rcases zq4 i with rfl | rfl | rfl | rfl <;> rcases fc7 w' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try first | exact absurd rfl h1 | exact absurd rfl h2
  · show RowOK (Y 0) (Y 4) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (Y 4 1 * dA Y 1) (by dx; ring) (mul_pos H.p41 H.a1)
  · show RowOK (Y 0) (Y 4) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (Y 4 1 * dA Y 2) (by dx; ring) (mul_pos H.p41 H.a2)
  · show RowOK (Y 0) (Y 4) (Y 3) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok3 (t * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos H.ht H.a1)
  · show RowOK (Y 0) (Y 4) (Y 5) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok3 (1 * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos one_pos H.a1)
  · show RowOK (Y 0) (Y 4) (Y 6) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (Y 4 1 * dA Y 6) (by dx; ring) (mul_pos H.p41 H.a6)
  · show RowOK (Y 4) (Y 3) (Y 0) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok3 (t * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos H.ht H.a1)
  · show RowOK (Y 4) (Y 3) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok_split (dA Y 1) (Y 3 1) (Y 4 1) (t * dA Y 1) H.a1 hbq (mul_pos H.ht H.a1) (by dx; ring) (by dx; ring)
  · show RowOK (Y 4) (Y 3) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok_split (dA Y 2) (Y 3 1) (Y 4 1) (t * dA Y 2) H.a2 hbq (mul_pos H.ht H.a2) (by dx; ring) (by dx; ring)
  · show RowOK (Y 4) (Y 3) (Y 5) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok3 ((s + t - 1) * dA Y 1) (by dx; ring) (by dx; ring) (by dx; ring) (mul_pos H.hst H.a1)
  · show RowOK (Y 4) (Y 3) (Y 6) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok_split (dA Y 6) (Y 3 1) (Y 4 1) (t * dA Y 6) H.a6 hbq (mul_pos H.ht H.a6) (by dx; ring) (by dx; ring)
  · show RowOK (Y 3) (Y 6) (Y 0) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (dA Y 6 * (Y 5 1 * t + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_et H))
  · show RowOK (Y 3) (Y 6) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (Y 3 1 * (gx Y)) (by dx; ring) (mul_pos H.p31 (gx_pos H hq1 hLam))
  · show RowOK (Y 3) (Y 6) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (-LamY Y) (by dx; ring) (neg_pos.2 hLam)
  · show RowOK (Y 3) (Y 6) (Y 4) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok_split (dA Y 6) (Y 3 1) (Y 4 1) (t * dA Y 6) H.a6 hbq (mul_pos H.ht H.a6) (by dx; ring) (by dx; ring)
  · show RowOK (Y 3) (Y 6) (Y 5) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (dA Y 6 * (Y 5 1 * (t - 1) + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_ets H ht1))
  · show RowOK (Y 6) (Y 0) (Y 1) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok2 (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det) (by dx; ring) (by dx; ring) (neg_pos.2 H.b1)
  · show RowOK (Y 6) (Y 0) (Y 2) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (dA Y 6) (by dx; ring) (H.a6)
  · show RowOK (Y 6) (Y 0) (Y 3) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (dA Y 6 * (Y 5 1 * t + Y 4 1 * s)) (by dx; ring) (mul_pos H.a6 (pos_et H))
  · show RowOK (Y 6) (Y 0) (Y 4) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (Y 4 1 * dA Y 6) (by dx; ring) (mul_pos H.p41 H.a6)
  · show RowOK (Y 6) (Y 0) (Y 5) (gg Y) (-(Y 4 - Y 0)) (Y 1 - Y 0)
    exact ok1 (Y 5 1 * dA Y 6) (by dx; ring) (mul_pos H.p51 H.a6)

theorem eo_core_Y' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht1 : 1 < t)
    (hq1 : 1 < Y 3 1) (hbq : Y 4 1 ≤ Y 3 1) (hLam : LamY Y < 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 4 - Y 0) = 0 ∧
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 5 - Y 0) = 0 := by
  obtain ⟨M0, hM⟩ := Filter.eventually_atTop.mp
    ((cell_y1' H ht1 hq1 hbq hLam).and (cell_y2' H ht1 hq1 hbq hLam))
  have pair : ∀ M : ℝ, M0 ≤ M →
      ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (M • gg Y - (-(Y 4 - Y 0))) = 0 := by
    intro M hMge
    obtain ⟨⟨⟨q1, hq1⟩, hρ1⟩, ⟨⟨q2, hq2⟩, hρ2⟩⟩ := hM M hMge
    have hσ1 : (Y 0 - Y 6) ∈ closure (convSet (y1 Y)) :=
      Minimality.CornerEQ.mem_closure_convSet
        (cellSet_subset_convSet (by norm_num) (y1_inj H) y1_mem hq1) (conv_y1 H)
    have hσ2 : -(Y 0 - Y 6) ∈ closure (convSet (y2 Y)) :=
      Minimality.CornerEQ.mem_closure_convSet
        (cellSet_subset_convSet (by norm_num) (y2_inj H) y2_mem hq2) (conv_y2 H)
    exact isRupert_or_pair_eq_zero (by norm_num) (by norm_num) E hE (y1 Y) (y1_inj H) (y2 Y)
      (y2_inj H) _ y1_mem y2_mem hρ1 hρ2 hσ1 hσ2 hnot
  have h1 := pair M0 le_rfl
  have h2 := pair (M0 + 1) (by linarith)
  rw [sub_neg_eq_add, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2
  have hg : ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ gg Y = 0 := by linarith
  have hU : ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 4 - Y 0) = 0 := by
    rw [hg, mul_zero, zero_add] at h1; exact h1
  refine ⟨hU, ?_⟩
  unfold gg at hg
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hU, smul_eq_mul, smul_eq_mul] at hg
  have hb := H.p41
  have : Y 4 1 * (((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 5 - Y 0)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hb.ne'
  · exact h

theorem eoRows_of' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (ht1 : 1 < t) (hLam : LamF x < 0) : EORows x :=
  fun E hE hnot =>
    eo_core_Y' C.facts ht1 C.hq1 (bq_le_of_not_facetCell F C.hnf) hLam E hE hnot

theorem tailK2_closed' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x) :
    IsRupert (Finset.univ.image x) :=
  tailK2_final C hC hK fun hL => eoRows_of' C (t_gt_one C hK) hL

/-- SATISFIABILITY: exact K2 shape (w434/S1.k2, line 3) with `Lam < 0`: the hypotheses of
`eo_core_Y'` (Facts, `1 < t`, `1 < q`, `b ≤ q`, `Lam < 0`) hold. -/
noncomputable def Ysat : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![72226163747/250000000000, 689652676953/200000000000, 159078245971/250000000000],
    ![196427/200000, 293213/200000, 6367/10000],
    ![798993/1000000, 73933/100000, 9243/125000], ![0, 0, 1]]

theorem sat_hyps :
    Facts Ysat (594679/1000000) (3484811/1000000) ∧ (1 : ℝ) < 3484811/1000000 ∧ 1 < Ysat 3 1 ∧
      Ysat 4 1 ≤ Ysat 3 1 ∧ LamY Ysat < 0 := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · constructor <;>
      first
      | (ext i; fin_cases i <;> simp [Ysat] <;> norm_num)
      | norm_num [Ysat, Matrix.det_fin_three]
  · simp [Ysat]; norm_num
  · simp [Ysat]; norm_num
  · simp [LamY, Ysat, Matrix.det_fin_three]; norm_num

end Minimality.TailK2Closed
