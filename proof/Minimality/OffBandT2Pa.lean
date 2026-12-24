module

public import Minimality.OffBandT2Free

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.OffBandT2Pa

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.OffBandT2Rows Minimality.OffBandT2Wire Minimality.OffBandT2Free Minimality.TailSplit Minimality.OffBandT2Guards

set_option maxHeartbeats 4000000 in
private theorem rayS6_mem_pa {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < s - 1) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx4 : 0 < (Y 4 2)*s - (Y 4 2) + (Y 5 2)*t) (hx5 : 0 < (Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2)) (hz : -(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1 = 0) (hx7 : 0 < (Y 4 1)*s - (Y 4 1) + (Y 5 1)*t) (hx8 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS6 Y)) ∧
      rayS6 Y ∈ closure (cellSet (Finset.univ.image Y) (yS6 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  refine mem_closure_cellSet_dir (d := (![0, -1, 0] + (-1) • (Y 3 - Y 2))) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5S i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, rayS6 Y]).det = (t) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.ht H.a6) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, rayS6 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, rayS6 Y]).det = ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.d4 h.symm)
  · have h0 : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, rayS6 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq H.e1 h.symm⟩
  · have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a6 H.hst) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rayS6 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = (s) * ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.hs H.a1) h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a1 H.hst) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h0 : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rayS6 Y]).det = 0 := by chkS
    have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inr ⟨h0, lt_of_lt_of_eq (mul_pos H.a1 H.hst) h.symm⟩
  · have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a6 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 hx1) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx2 h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rayS6 Y]).det = ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) * ((s + t - 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.a2 H.hst) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx3 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 0 - Y 2, rayS6 Y]).det = (((Y 4 2)*s - (Y 4 2) + (Y 5 2)*t)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx4 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 3 - Y 2, rayS6 Y]).det = (((Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx5 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 4 - Y 2, rayS6 Y]).det = (((Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx5 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 5 - Y 2, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx2 h.symm)
  · have h : (Matrix.of ![Y 1 - Y 2, Y 6 - Y 2, rayS6 Y]).det = ((-(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1)) := by chkS
    have hd : (Matrix.of ![Y 1 - Y 2, Y 6 - Y 2, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = Y 3 0 := by chkS
    exact Or.inr ⟨h.trans hz, lt_of_lt_of_eq H.p30 hd.symm⟩
  · have h : (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1, rayS6 Y]).det = (((Y 4 1)*s - (Y 4 1) + (Y 5 1)*t)) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx7 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, rayS6 Y]).det = ((-(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1)) := by chkS
    have hd : (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, (![0, -1, 0] + (-1) • (Y 3 - Y 2))]).det = Y 3 0 := by chkS
    exact Or.inr ⟨h.trans hz, lt_of_lt_of_eq H.p30 hd.symm⟩
  · have h : (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, rayS6 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, rayS6 Y]).det = ((Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det) := by chkS
    exact Or.inl (lt_of_lt_of_eq H.e1 h.symm)
  · have h : (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, rayS6 Y]).det = ((-(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1))) := by chkS
    exact Or.inl (lt_of_lt_of_eq hx8 h.symm)

private theorem label6_pa {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hx1 : 0 < s - 1) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx4 : 0 < (Y 4 2)*s - (Y 4 2) + (Y 5 2)*t) (hx5 : 0 < (Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2)) (hx570 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*s + (Y 4 1)*(Y 5 0)*s + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) - s - t + 1) (hz : -(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1 = 0) (hx7 : 0 < (Y 4 1)*s - (Y 4 1) + (Y 5 1)*t) (hx8 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ HasInwardMotion ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y := by
  obtain ⟨hq₀, hρ⟩ := rayS6_mem_pa H hx1 hx2 hx3 hx4 hx5 hz hx7 hx8
  have hσ := sigS6_mem H hx570 hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (hasInwardMotion_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yS6 Y)
    (yS6_inj H) (Finset.univ.image Y) yS6_mem hρ hσ hlt)



/-! ## P4 with its three trivial guards derived from `1 < s` -/


/-- Row P4 `<Y2 - Y5, Y3 - Y4>_G >= 0` (cycle C12536, ray `Y3 - Y4`): the guards `hx1 (s > 1)`,
`hx4 (r > c)`, `hx7 (q > b)` follow from `1 < s`; the remaining six are named-split hypotheses. -/
private theorem p4_pa {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s) (hx2 : 0 < -(Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2)) (hx3 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) - (Y 4 0)*(Y 5 2)*s + (Y 4 0)*(Y 5 2) + (Y 4 0)*s - (Y 4 0) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 4 2)*(Y 5 0)*s - (Y 4 2)*(Y 5 0) + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) + (Y 5 2)*s + (Y 5 2)*t - (Y 5 2) - s - t + 1) (hx5 : 0 < (Y 4 0)*(Y 5 2)*t - (Y 4 2)*(Y 5 0)*t + (Y 4 2)*s + (Y 4 2)*t - (Y 4 2)) (hx570 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*s + (Y 4 1)*(Y 5 0)*s + (Y 5 0)*t + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1) - s - t + 1) (hz : -(Y 4 0)*s + (Y 4 0) - (Y 5 0)*t + s + t - 1 = 0)  (hx8 : 0 < -(Y 4 0)*(Y 5 1)*s + (Y 4 0)*(Y 5 1) + (Y 4 1)*(Y 5 0)*s - (Y 4 1)*(Y 5 0) + (Y 5 1)*s + (Y 5 1)*t - (Y 5 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ HasInwardMotion ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y :=
  label6_pa H (hx1 := sub_pos.2 hs1)
    (hx4 := by nlinarith [mul_pos H.p42 (sub_pos.2 hs1), mul_pos H.p52 H.ht])
    (hx7 := by nlinarith [mul_pos H.p41 (sub_pos.2 hs1), mul_pos H.p51 H.ht])
    (hx2 := hx2) (hx3 := hx3) (hx5 := hx5) (hx570 := hx570) (hz := hz) (hx8 := hx8) E hE hnot

private theorem p4_Y_pa {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2) (hpa : Y 4 0 = Y 3 0)
    (hN : 0 < Y 3 1 * Y 5 0 - Y 3 0 * (Y 5 1 - 1) ∧
  0 < -(Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det ∧
  0 < -(Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det ∧
  0 < -(Matrix.of ![Y 5 - Y 1, Y 6 - Y 1, Y 3 - Y 4]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ HasInwardMotion ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  obtain ⟨hqd, g2, g5, g8⟩ := hN
  obtain ⟨hX, hYn, -⟩ := xy_T2 H hs1 hσ hτ hA4
  have d5 := H.d5
  have hqd' := hqd
  have hpa' := hpa
  rw [e31, e30] at hqd'
  rw [e30] at hpa'
  exF at d5 g2 g5 g8
  exact p4_pa H hs1 (by linarith) (by linarith [hX, hYn, d5]) (by linarith) (by linarith)
    (by linarith) (by linarith) E hE hnot

theorem p4AtPa : P4AtPa := by
  intro x F s t hdom hT hg' hst hσ hR h
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hgm := gm_of_mirror F C.facts hg'
  have hσB := sigB_of_sigma F C.facts hσ
  have hτ := tau_of_T2 hdom hst hσ
  exact row_of F hR fun E hE hn =>
    p4_Y_pa C.facts hs1 hσB hτ C.hA4 h.symm
      ⟨p4ii_of C.facts hs1 hσB hτ C.hA4 hgm, p4iii_of C.facts hs1,
        p4iv_of C.facts hs1 h.le, p4v_of C.facts hs1 h.le⟩ E hE hn

end Minimality.OffBandT2Pa
