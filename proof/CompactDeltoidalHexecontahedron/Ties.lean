module

public import CompactDeltoidalHexecontahedron.Near
public import CompactDeltoidalHexecontahedron.TubeCharts
public import CompactDeltoidalHexecontahedron.CapCharts
public import CompactDeltoidalHexecontahedron.MCharts

@[expose] public section

/-!
# The charts are enough

`tube_noPassage`, `cap_noPassage` and `axis_noPassage`: no pose of the tube, of the cap or around the view `(1, 0, 0)` is a passage. `Cover.lean` has the choice of the chart for a pose.
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field Compact.Local
open scoped Matrix

local notation "φ" => Compact.golden

/-! ### The tube -/

theorem tube_noPassage {N W1 W2 h a1 a2 a3 : ℝ} (H : InTube N W1 W2 h a1 a2 a3) : tie.NoPassage N W1 W2 h a1 a2 a3 := by
  have key : ∀ {N W1 W2 h a1 a2 a3 : ℝ}, InTube N W1 W2 h a1 a2 a3 → 0 ≤ W2 → tie.NoPassage N W1 W2 h a1 a2 a3 := by
    refine tube_cover fun {s x r c1 c2 c3} hs hs' hx hx' hr hr' hc W2 d1 d2 d3 e1 e2 e3 e4 => ?_
    obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, (rfl | rfl) | (rfl | rfl) | (rfl | rfl)⟩ := hc
    all_goals subst e1 e2 e3 e4
    · exact Tube.chart_noPassage tube_p1 (x := ⟨16 * s, x, r, c2, c3⟩) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_val) (by chart_val) (by chart_val) (by chart_val) (by chart_val)
    · exact Tube.chart_noPassage tube_m1 (x := ⟨16 * s, x, r, c2, c3⟩) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_val) (by chart_val) (by chart_val) (by chart_val) (by chart_val)
    · exact Tube.chart_noPassage tube_p2 (x := ⟨16 * s, x, r, c1, c3⟩) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_val) (by chart_val) (by chart_val) (by chart_val) (by chart_val)
    · exact Tube.chart_noPassage tube_m2 (x := ⟨16 * s, x, r, c1, c3⟩) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_val) (by chart_val) (by chart_val) (by chart_val) (by chart_val)
    · exact Tube.chart_noPassage tube_p3 (x := ⟨16 * s, x, r, c1, c2⟩) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_val) (by chart_val) (by chart_val) (by chart_val) (by chart_val)
    · exact Tube.chart_noPassage tube_m3 (x := ⟨16 * s, x, r, c1, c2⟩) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_val) (by chart_val) (by chart_val) (by chart_val) (by chart_val)
  rcases le_total 0 W2 with h2 | h2
  · exact key H h2
  · obtain ⟨n0, w0, w1, w2, d0, d1, d2, d3⟩ := H
    refine mirror_tie (key ⟨n0, w0, w1, by rwa [abs_neg], ?_, ?_, ?_, ?_⟩ (by linarith))
    · convert d0 using 1; ring
    · rw [← abs_neg]; convert d1 using 2 <;> ring_nf
    · rw [← abs_neg]; convert d2 using 2 <;> ring_nf
    · convert d3 using 2 <;> ring_nf

/-! ### The cap -/

/-- Uses the chart `c` for the point `x`. -/
macro "cap_chart " c:ident x:term : tactic => `(tactic|
  exact (Frame.chart_use $c $x (by decide) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_side) (by simp)).resolve_left (by simp))

theorem noPassage_id {f : Frame} {N W1 W2 h : ℝ} : f.NoPassage N W1 W2 h 0 0 0 := by
  have : f.rot 0 0 0 = 0 := by simp [Frame.rot]
  unfold Frame.NoPassage; rw [this]; exact not_passage_identity _ _

theorem cap_id {v y1 y2 r c1 c2 c3 : ℝ} (hv : 0 < v) (hv' : v ≤ 5 / 256) (hy : Side y1 y2) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : Face c1 c2 c3) :
    tie.NoPassage 1 (v * y1) (v * y2) 1 (12 * v ^ 2 * (r * c1)) (3 / 2 * v * (r * c2)) (3 / 2 * v * (r * c3)) := by
  rcases hy with ⟨⟨m1, m1'⟩, ⟨m2, m2'⟩, rfl | rfl | rfl⟩ <;> rcases hc with ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, (rfl | rfl) | (rfl | rfl) | (rfl | rfl)⟩
  · cap_chart cap_id_p2_p1 ⟨16 * v, y2, r, c2, c3⟩
  · cap_chart cap_id_p2_m1 ⟨16 * v, y2, r, c2, c3⟩
  · cap_chart cap_id_p2_p2 ⟨16 * v, y2, r, c1, c3⟩
  · cap_chart cap_id_p2_m2 ⟨16 * v, y2, r, c1, c3⟩
  · refine (Frame.chart_use cap_id_p2_p3 ⟨16 * v, y2, r, c1, c2⟩ (by decide) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_side) (by simp)).elim ?_ id
    rintro ⟨R, hR, h⟩
    obtain rfl := List.mem_singleton.mp hR
    have g := golden_pos
    have g' := golden_upper
    have b := mul_le_mul hv' (by linarith : r * 1 ≤ 1) (by positivity) (by norm_num)
    refine tube_noPassage (inTube_of_region h (by decide) (by decide) (by chart_side) (by linarith) (by linarith) (by positivity) ?_)
    have b1 : |v * y2 * (3 / 2 * v * (r * c2))| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have : |3 / 2 * v * (r * c2)| ≤ 1 / 32 := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hr]
        nlinarith [mul_le_mul hr' (abs_le.mpr ⟨l2, u2⟩) (abs_nonneg c2) zero_le_one, mul_nonneg hr (abs_nonneg c2)]
      nlinarith [mul_nonneg hv.le m2, abs_nonneg (3 / 2 * v * (r * c2)), mul_le_mul hv' m2' m2 (by norm_num)]
    have b2 : 0 ≤ v * 1 * (3 / 2 * v * (r * 1)) := by positivity
    unfold E2 E3
    nlinarith [abs_le.mp b1]
  · cap_chart cap_id_p2_m3 ⟨16 * v, y2, r, c1, c2⟩
  · cap_chart cap_id_m2_p1 ⟨16 * v, y2, r, c2, c3⟩
  · cap_chart cap_id_m2_m1 ⟨16 * v, y2, r, c2, c3⟩
  · cap_chart cap_id_m2_p2 ⟨16 * v, y2, r, c1, c3⟩
  · cap_chart cap_id_m2_m2 ⟨16 * v, y2, r, c1, c3⟩
  · cap_chart cap_id_m2_p3 ⟨16 * v, y2, r, c1, c2⟩
  · cap_chart cap_id_m2_m3 ⟨16 * v, y2, r, c1, c2⟩
  · cap_chart cap_id_p3_p1 ⟨16 * v, y1, r, c2, c3⟩
  · cap_chart cap_id_p3_m1 ⟨16 * v, y1, r, c2, c3⟩
  · cap_chart cap_id_p3_p2 ⟨16 * v, y1, r, c1, c3⟩
  · cap_chart cap_id_p3_m2 ⟨16 * v, y1, r, c1, c3⟩
  · cap_chart cap_id_p3_p3 ⟨16 * v, y1, r, c1, c2⟩
  · cap_chart cap_id_p3_m3 ⟨16 * v, y1, r, c1, c2⟩

theorem cap_far {z t y1 y2 c1 c2 c3 : ℝ} (hz : 0 < z) (hz' : z ≤ 5 / 256) (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : Side y1 y2) (hc : Face c1 c2 c3) :
    tie.NoPassage 1 (z * (t * y1)) (z * (t * y2)) 1 (12 * z ^ 2 * c1) (3 / 2 * z * c2) (3 / 2 * z * c3) := by
  rcases hy with ⟨⟨m1, m1'⟩, ⟨m2, m2'⟩, rfl | rfl | rfl⟩ <;> rcases hc with ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, (rfl | rfl) | (rfl | rfl) | (rfl | rfl)⟩
  · cap_chart cap_far_A_p1 ⟨16 * z, y2, t, c2, c3⟩
  · cap_chart cap_far_A_m1 ⟨16 * z, y2, t, c2, c3⟩
  · cap_chart cap_far_A_p2 ⟨16 * z, y2, t, c1, c3⟩
  · cap_chart cap_far_A_m2 ⟨16 * z, y2, t, c1, c3⟩
  · cap_chart cap_far_A_p3 ⟨16 * z, y2, t, c1, c2⟩
  · cap_chart cap_far_A_m3 ⟨16 * z, y2, t, c1, c2⟩
  · cap_chart cap_far_D_p1 ⟨16 * z, y2, t, c2, c3⟩
  · cap_chart cap_far_D_m1 ⟨16 * z, y2, t, c2, c3⟩
  · cap_chart cap_far_D_p2 ⟨16 * z, y2, t, c1, c3⟩
  · cap_chart cap_far_D_m2 ⟨16 * z, y2, t, c1, c3⟩
  · cap_chart cap_far_D_p3 ⟨16 * z, y2, t, c1, c2⟩
  · cap_chart cap_far_D_m3 ⟨16 * z, y2, t, c1, c2⟩
  · cap_chart cap_far_C_p1 ⟨16 * z, y1, t, c2, c3⟩
  · cap_chart cap_far_C_m1 ⟨16 * z, y1, t, c2, c3⟩
  · cap_chart cap_far_C_p2 ⟨16 * z, y1, t, c1, c3⟩
  · cap_chart cap_far_C_m2 ⟨16 * z, y1, t, c1, c3⟩
  · cap_chart cap_far_C_p3 ⟨16 * z, y1, t, c1, c2⟩
  · cap_chart cap_far_C_m3 ⟨16 * z, y1, t, c1, c2⟩

theorem cap_unit {W1 W2 a1 a2 a3 : ℝ} (h1 : |W1| ≤ 5 / 256) (h2 : 0 ≤ W2) (h2' : W2 ≤ 5 / 256) (g1 : |a1| ≤ 12 * (5 / 256) ^ 2) (g2 : |a2| ≤ 3 / 2 * (5 / 256)) (g3 : |a3| ≤ 3 / 2 * (5 / 256)) :
    tie.NoPassage 1 W1 W2 1 a1 a2 a3 := by
  refine near_cover (P := fun W1 W2 a1 a2 a3 => tie.NoPassage 1 W1 W2 1 a1 a2 a3) (K1 := 3 / 2) (K2 := 12) (S := 5 / 256) (by norm_num) (by norm_num) (fun _ _ => noPassage_id)
    cap_id cap_far (by norm_num) h1 h2 h2' g1 g2 g3

theorem cap_noPassage {N W1 W2 h a1 a2 a3 : ℝ} (H : InCap N W1 W2 h a1 a2 a3) : tie.NoPassage N W1 W2 h a1 a2 a3 := by
  have key : ∀ {N W1 W2 h a1 a2 a3 : ℝ}, InCap N W1 W2 h a1 a2 a3 → 0 ≤ W2 → tie.NoPassage N W1 W2 h a1 a2 a3 := by
    rintro N W1 W2 h a1 a2 a3 ⟨hN, hh, w1, w2, h1, h2, h3⟩ p
    have b : ∀ {x n b : ℝ}, 0 < n → |x| ≤ b * n → |x / n| ≤ b := fun hn h => by rwa [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have := (cap_unit (b hN (by linarith : |W1| ≤ 5 / 256 * N)) (div_nonneg p hN.le) ((le_abs_self _).trans (b hN (by linarith : |W2| ≤ 5 / 256 * N))) (b hh (by linarith : |a1| ≤ _ * h))
      (b hh (by linarith : |a2| ≤ _ * h)) (b hh (by linarith : |a3| ≤ _ * h))).scale hN.ne' hh.ne'
    simpa only [mul_one, mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hh.ne'] using this
  rcases le_total 0 W2 with h2 | h2
  · exact key H h2
  · obtain ⟨n0, h0, w1, w2, g1, g2, g3⟩ := H
    exact mirror_tie (key ⟨n0, h0, w1, by rwa [abs_neg], by rwa [abs_neg], by rwa [abs_neg], g3⟩ (by linarith))

/-! ### The view `(1, 0, 0)` -/

/-- Uses the chart `c` for the point `x`. -/
macro "axis_chart " c:ident x:term : tactic => `(tactic|
  exact (Frame.chart_use $c $x (by decide) (by decide) (by decide) (by chart_side) (by chart_pos) (by chart_side) (by chart_side)
    (by rintro _ ⟨⟩; exact ⟨by simpa [mon], by assumption⟩)).resolve_left (by simp))

/-- The mirror `x ↦ -x` doesn't give a larger trace. -/
def MirrorX (W1 W2 a1 a2 a3 : ℝ) : Prop := 0 ≤ Field.gR (Pt.val φ ((1, 0, 0), (0, 0, 0), (0, 0, 0))) (axis.view 1 W1 W2) 1 (axis.rot a1 a2 a3)

theorem axis_id {v y1 y2 r c1 c2 c3 : ℝ} (hv : 0 < v) (hv' : v ≤ 3 / 32) (hy : Side y1 y2) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : Face c1 c2 c3) (pos : 0 ≤ v * y1)
    (hm : MirrorX (v * y1) (v * y2) (16 * v ^ 2 * (r * c1)) (1 * v * (r * c2)) (1 * v * (r * c3))) :
    axis.NoPassage 1 (v * y1) (v * y2) 1 (16 * v ^ 2 * (r * c1)) (1 * v * (r * c2)) (1 * v * (r * c3)) := by
  obtain ⟨⟨m1, m1'⟩, ⟨m2, m2'⟩, hy⟩ := hy
  have m1 : 0 ≤ y1 := nonneg_of_mul_nonneg_right pos hv
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, hc⟩ := hc
  rcases hy with rfl | rfl | rfl
  · rcases hc with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · axis_chart m_id_p2_p1 ⟨16 * v, y2, r, c2, c3⟩
    · axis_chart m_id_p2_m1 ⟨16 * v, y2, r, c2, c3⟩
    · axis_chart m_id_p2_p2 ⟨16 * v, y2, r, c1, c3⟩
    · axis_chart m_id_p2_m2 ⟨16 * v, y2, r, c1, c3⟩
    · axis_chart m_id_p2_p3 ⟨16 * v, y2, r, c1, c2⟩
    · axis_chart m_id_p2_m3 ⟨16 * v, y2, r, c1, c2⟩
  · linarith
  · rcases hc with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · axis_chart m_id_p3_p1 ⟨16 * v, y1, r, c2, c3⟩
    · axis_chart m_id_p3_m1 ⟨16 * v, y1, r, c2, c3⟩
    · axis_chart m_id_p3_p2 ⟨16 * v, y1, r, c1, c3⟩
    · axis_chart m_id_p3_m2 ⟨16 * v, y1, r, c1, c3⟩
    · axis_chart m_id_p3_p3 ⟨16 * v, y1, r, c1, c2⟩
    · axis_chart m_id_p3_m3 ⟨16 * v, y1, r, c1, c2⟩

theorem axis_far {z t y1 y2 c1 c2 c3 : ℝ} (hz : 0 < z) (hz' : z ≤ 3 / 32) (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : Side y1 y2) (hc : Face c1 c2 c3) (pos : 0 ≤ z * (t * y1))
    (hm : MirrorX (z * (t * y1)) (z * (t * y2)) (16 * z ^ 2 * c1) (1 * z * c2) (1 * z * c3)) :
    axis.NoPassage 1 (z * (t * y1)) (z * (t * y2)) 1 (16 * z ^ 2 * c1) (1 * z * c2) (1 * z * c3) := by
  obtain ⟨⟨m1, m1'⟩, ⟨m2, m2'⟩, hy⟩ := hy
  have go : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 → y1 = 1 ∨ y2 = 1 → MirrorX (z * (t * y1)) (z * (t * y2)) (16 * z ^ 2 * c1) (1 * z * c2) (1 * z * c3) →
      axis.NoPassage 1 (z * (t * y1)) (z * (t * y2)) 1 (16 * z ^ 2 * c1) (1 * z * c2) (1 * z * c3) := by
    intro y1 y2 m1 m1' m2 m2' hy hm
    obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, hc⟩ := hc
    rcases hy with rfl | rfl <;> rcases hc with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · axis_chart m_far_A_p1 ⟨16 * z, y2, t, c2, c3⟩
    · axis_chart m_far_A_m1 ⟨16 * z, y2, t, c2, c3⟩
    · axis_chart m_far_A_p2 ⟨16 * z, y2, t, c1, c3⟩
    · axis_chart m_far_A_m2 ⟨16 * z, y2, t, c1, c3⟩
    · axis_chart m_far_A_p3 ⟨16 * z, y2, t, c1, c2⟩
    · axis_chart m_far_A_m3 ⟨16 * z, y2, t, c1, c2⟩
    · axis_chart m_far_C_p1 ⟨16 * z, y1, t, c2, c3⟩
    · axis_chart m_far_C_m1 ⟨16 * z, y1, t, c2, c3⟩
    · axis_chart m_far_C_p2 ⟨16 * z, y1, t, c1, c3⟩
    · axis_chart m_far_C_m2 ⟨16 * z, y1, t, c1, c3⟩
    · axis_chart m_far_C_p3 ⟨16 * z, y1, t, c1, c2⟩
    · axis_chart m_far_C_m3 ⟨16 * z, y1, t, c1, c2⟩
  rcases ht.eq_or_lt with rfl | h0
  · -- the view itself: `y₁` and `y₂` don't matter
    simpa using go (y1 := 1) (y2 := 0) zero_le_one le_rfl le_rfl zero_le_one (.inl rfl) (by simpa using hm)
  · have m1 : 0 ≤ y1 := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right pos hz) h0
    exact go m1 m1' m2 m2' (hy.imp_right fun h => h.resolve_left (by linarith)) hm

theorem axis_unit {W1 W2 a1 a2 a3 : ℝ} (h1 : |W1| ≤ 3 / 32) (h2 : 0 ≤ W2) (h2' : W2 ≤ 3 / 32) (g1 : |a1| ≤ 16 * (3 / 32) ^ 2) (g2 : |a2| ≤ 1 * (3 / 32)) (g3 : |a3| ≤ 1 * (3 / 32)) :
    0 ≤ W1 → MirrorX W1 W2 a1 a2 a3 → axis.NoPassage 1 W1 W2 1 a1 a2 a3 := by
  refine near_cover (P := fun W1 W2 a1 a2 a3 => 0 ≤ W1 → MirrorX W1 W2 a1 a2 a3 → axis.NoPassage 1 W1 W2 1 a1 a2 a3) (K1 := 1) (K2 := 16) (S := 3 / 32) (by norm_num) (by norm_num)
    (fun _ _ _ _ => noPassage_id) axis_id axis_far (by norm_num) h1 h2 h2' g1 g2 g3

end CompactDeltoidalHexecontahedron

end
