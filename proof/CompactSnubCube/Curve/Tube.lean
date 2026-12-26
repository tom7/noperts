module

public import CompactSnubCube.Curve.Charts

@[expose] public section

/-!
# The charts cover the poses near the ties

`tube_noPassage`: no pose of the region `tube` is a passage. The coordinates `μ`, `Q`, `a`, `b`, `d` are those of `Tie.lean`. There are these cases.

* A. `μ ≥ 15 / 256`: near the curve of the ties, `μ = d` and `Q = a = b = 0`. The charts `tie` use the distance from it.
* B. `μ ≤ 15 / 256`: near the end of the curve. Here `Q`, `a` and `b` count as squares. The charts `one` are for the poses where a coordinate of the rotation is the largest, and the
  charts `two` for those where `μ` or `Q` is the largest.

Some boxes of the charts `one` and `two` are near the curve; there case A applies (`near_curve`). In one chart there is a corner where `μ` and `d` are small, `Q` is large, and an edge of
the cube is seen almost end-on; it has three charts of its own (`corner`).
-/

namespace CompactSnubCube.Curve

open Compact Compact.Field Compact.Local
open scoped Matrix

variable {x w : ℝ}

instance : Nonempty (Fin (list 0).length) := ⟨⟨0, by decide⟩⟩

theorem noPassage_one (μ Q : ℝ) : NoPassage x w μ Q 0 0 0 := by
  have : rot 0 0 0 = 0 := by funext i; fin_cases i <;> simp [rot]
  unfold NoPassage; rw [this]; exact not_passage_identity _ _

/-! ### How to use a chart -/

/-- A chart with regions, where the values of the coordinates are given. -/
theorem of_chart (hw : Near x w) {v0 r0 : ℕ} {m q a b d : List Mono} {S : Dims} {regs : List (List (List Mono))} {lo hi : V5 ℤ}
    (h : (chart v0 r0 m q a b d S regs).OkAll others lo hi) (z : V5 ℝ) {μ Q α β δ : ℝ} (hv : 0 < v0 ∧ 0 < r0 ∧ lo.x0 = 0 ∧ 0 < S.den.x0) (hs : 0 < z.x0) (hz : In S.den lo hi z)
    (e : sumR m z / v0 = μ ∧ sumR q z / (3 * v0) = Q ∧ 3 * sumR a z / r0 = α ∧ 3 * sumR b z / r0 = β ∧ sumR d z / r0 = δ) : (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ sumR p z) ∨ NoPassage x w μ Q α β δ := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  have hd : (0 : ℝ) < S.den.x0 := by exact_mod_cast hv.2.2.2
  exact chart_noPassage hw h hv.1 hv.2.1 hz (by rw [hv.2.2.1, Int.cast_zero]; exact mul_pos hd hs) hs

/-- The same without regions. -/
theorem of_chart' (hw : Near x w) {v0 r0 : ℕ} {m q a b d : List Mono} {S : Dims} {lo hi : V5 ℤ}
    (h : (chart v0 r0 m q a b d S).OkAll others lo hi) (z : V5 ℝ) {μ Q α β δ : ℝ} (hv : 0 < v0 ∧ 0 < r0 ∧ lo.x0 = 0 ∧ 0 < S.den.x0) (hs : 0 < z.x0) (hz : In S.den lo hi z)
    (e : sumR m z / v0 = μ ∧ sumR q z / (3 * v0) = Q ∧ 3 * sumR a z / r0 = α ∧ 3 * sumR b z / r0 = β ∧ sumR d z / r0 = δ) : NoPassage x w μ Q α β δ :=
  (of_chart hw h z hv hs hz e).resolve_left (by simp)

/-! ### Case A: near the curve -/

section
variable (hw : Near x w)
include hw

theorem tie {s r c0 c1 c2 c3 : ℝ} (hs : 0 < s) (hs' : s ≤ 3 / 16) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (h0 : 0 ≤ c0 ∧ c0 ≤ 1) (h1 : -1 ≤ c1 ∧ c1 ≤ 1) (h2 : -1 ≤ c2 ∧ c2 ≤ 1)
    (h3 : -1 ≤ c3 ∧ c3 ≤ 1) (h : c0 = 1 ∨ (c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1) ∨ (c3 = 1 ∨ c3 = -1)) :
    NoPassage x w s (12 * s ^ 2 * (r * c0)) (12 * s ^ 2 * (r * c1)) (12 * s ^ 2 * (r * c2)) (s + s * (r * c3)) := by
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  obtain ⟨h3, h3'⟩ := h3
  rcases h with rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · refine of_chart' hw tie_q ⟨16 * s, r, c3, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw tie_xp ⟨16 * s, r, c0, c2, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw tie_xm ⟨16 * s, r, c0, c2, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw tie_yp ⟨16 * s, r, c0, c1, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw tie_ym ⟨16 * s, r, c0, c1, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw tie_zp ⟨16 * s, r, c0, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw tie_zm ⟨16 * s, r, c0, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side

theorem case_A {μ Q a b d : ℝ} (hμ : 0 < μ) (hμ' : μ ≤ 3 / 16) (hQ : 0 ≤ Q) (hQ' : Q ≤ 6 * μ ^ 2) (ha : |a| ≤ 6 * μ ^ 2) (hb : |b| ≤ 6 * μ ^ 2) (hd : |d - μ| ≤ μ / 2) :
    NoPassage x w μ Q a b d := by
  have p2 : 0 < 12 * μ ^ 2 := by positivity
  obtain ⟨r, c, hr, hr', h, i, hi⟩ := polar ![Q / (12 * μ ^ 2), a / (12 * μ ^ 2), b / (12 * μ ^ 2), (d - μ) / μ] (m := 1 / 2) (by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, abs_div, abs_of_pos p2, abs_of_pos hμ, abs_of_nonneg hQ] <;>
      rw [div_le_iff₀ (by positivity)] <;> linarith)
  obtain ⟨e0, b0, s0⟩ := h 0
  obtain ⟨e1, b1, -⟩ := h 1
  obtain ⟨e2, b2, -⟩ := h 2
  obtain ⟨e3, b3, -⟩ := h 3
  simp only [Matrix.cons_val] at e0 e1 e2 e3 s0
  have s0 := s0 (div_nonneg hQ p2.le)
  have := tie hw hμ hμ' hr hr' ⟨s0, b0.2⟩ b1 b2 b3 (by
    fin_cases i
    · exact .inl (hi.resolve_right fun h => by have : c 0 = -1 := h; linarith)
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr hi)))
  rw [← e0, ← e1, ← e2, ← e3] at this
  convert this using 1 <;> field_simp
  ring

/-- A box of a chart near the curve: `μ = s m`, `Q = 8 s² k` and so on. -/
theorem near_curve {s m k α β δ : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm' : m ≤ 1) (hk : 0 ≤ k) (hm : 0 ≤ m) (h1 : 0 ≤ 2 * δ - m) (h2 : 0 ≤ 3 * m - 2 * δ) (h3 : 0 ≤ 6 * m ^ 2 - 8 * k)
    (h4 : 0 ≤ 6 * m ^ 2 - 8 * α) (h5 : 0 ≤ 6 * m ^ 2 + 8 * α) (h6 : 0 ≤ 6 * m ^ 2 - 8 * β) (h7 : 0 ≤ 6 * m ^ 2 + 8 * β) :
    NoPassage x w (s * m) (8 * s ^ 2 * k) (8 * s ^ 2 * α) (8 * s ^ 2 * β) (s * δ) := by
  rcases hm.eq_or_lt with rfl | h0
  · obtain rfl : α = 0 := by linarith
    obtain rfl : β = 0 := by linarith
    obtain rfl : δ = 0 := by linarith
    simpa using noPassage_one _ _
  · have g := fun {x} (h : 0 ≤ x) => mul_nonneg (sq_nonneg s) h
    have g' := fun {x} (h : 0 ≤ x) => mul_nonneg hs.le h
    refine case_A hw (by positivity) (by nlinarith) (by positivity) (by linarith [g h3]) (abs_le.mpr ⟨by linarith [g h5], by linarith [g h4]⟩)
      (abs_le.mpr ⟨by linarith [g h7], by linarith [g h6]⟩) (abs_le.mpr ⟨by linarith [g' h1], by linarith [g' h2]⟩)

/-! ### Case B: near the end of the curve -/

/-- A coordinate of the rotation is the largest. -/
theorem one {s m k c0 c1 c2 : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm : -1 ≤ m ∧ m ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1) (h0 : -1 ≤ c0 ∧ c0 ≤ 1) (h1 : -1 ≤ c1 ∧ c1 ≤ 1) (h2 : -1 ≤ c2 ∧ c2 ≤ 1)
    (h : (c0 = 1 ∨ c0 = -1) ∨ (c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1)) : NoPassage x w (s * m) (8 * s ^ 2 * k) (8 * s ^ 2 * c0) (8 * s ^ 2 * c1) (s * c2) := by
  obtain ⟨hm, hm'⟩ := hm
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · refine of_chart' hw one_xp ⟨16 * s, m, k, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw one_xm ⟨16 * s, m, k, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw one_yp ⟨16 * s, m, k, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw one_ym ⟨16 * s, m, k, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine (of_chart hw one_zp ⟨16 * s, m, k, c0, c1⟩ ?_ ?_ ?_ ?_).elim (fun ⟨R, hR, h⟩ => ?_) id
    any_goals chart_side
    obtain rfl := List.mem_singleton.mp hR
    simp [sumR, Mono.val, mon] at h
    refine near_curve hw hs hs' hm' hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  · refine of_chart' hw one_zm ⟨16 * s, m, k, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side

/-- The corner: `μ` and `d` are small, and `Q` is large. -/
theorem corner {s m r c0 c1 : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (h0 : -1 ≤ c0 ∧ c0 ≤ 1) (h1 : -1 ≤ c1 ∧ c1 ≤ 1) :
    NoPassage x w (s * m) (8 * s ^ 2) (8 * s ^ 2 * (r * c0)) (8 * s ^ 2 * (r * c1)) (s * r) := by
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  have u : ∀ {a b : ℝ}, 0 < b → a ≤ b → a / b ≤ 1 := fun hb h => (div_le_one hb).mpr h
  have v : ∀ {b c : ℝ}, 0 ≤ b → b ≤ 1 → -1 ≤ c → c ≤ 1 → -1 ≤ b * c ∧ b * c ≤ 1 := fun h h' k k' => ⟨by nlinarith, by nlinarith⟩
  rcases le_total (max m r) (16 * s) with h | h
  · obtain ⟨g, g'⟩ := max_le_iff.mp h
    have p : 0 < 16 * s := by positivity
    have := u p g
    have := u p g'
    have : 0 ≤ m / (16 * s) := by positivity
    have : 0 ≤ r / (16 * s) := by positivity
    have w : ∀ {c : ℝ}, -1 ≤ c → c ≤ 1 → -1 ≤ 64 / 5 * s * c ∧ 64 / 5 * s * c ≤ 1 := fun k k' => v (by positivity) (by linarith) k k'
    obtain ⟨w0, w0'⟩ := w h0 h0'
    obtain ⟨w1, w1'⟩ := w h1 h1'
    have : s ^ 2 ≤ (5 / 64) ^ 2 := by gcongr
    refine of_chart' hw corner_p ⟨128 * s ^ 2, m / (16 * s), r / (16 * s), 64 / 5 * s * c0, 64 / 5 * s * c1⟩ ?_ (by show 0 < 128 * s ^ 2; positivity) ?_ ?_
    · decide
    · have := sq_nonneg s
      refine in_box ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> constructor <;> linarith
    · simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have sm := mul_nonneg hs.le hm
  have sr := mul_nonneg hs.le hr
  have sm' : s * m ≤ 5 / 64 := by nlinarith
  have sr' : s * r ≤ 5 / 64 := by nlinarith
  rcases le_total r m with g | g
  · have p : 0 < m := by rw [max_eq_left g] at h; linarith
    have := u p g
    have : 0 ≤ r / m := by positivity
    have : 0 ≤ 8 * s / m := by positivity
    have : 8 * s / m ≤ 1 / 2 := by rw [max_eq_left g] at h; rw [div_le_iff₀ p]; linarith
    obtain ⟨w0, w0'⟩ := v hm hm' h0 h0'
    obtain ⟨w1, w1'⟩ := v hm hm' h1 h1'
    refine of_chart' hw corner_t ⟨16 * (s * m), 8 * s / m, r / m, m * c0, m * c1⟩ ?_ (by show 0 < 16 * (s * m); positivity) ?_ ?_
    · decide
    · refine in_box ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> constructor <;> linarith
    · simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · have p : 0 < r := by rw [max_eq_right g] at h; linarith
    have := u p g
    have : 0 ≤ m / r := by positivity
    have : 0 ≤ 8 * s / r := by positivity
    have : 8 * s / r ≤ 1 / 2 := by rw [max_eq_right g] at h; rw [div_le_iff₀ p]; linarith
    obtain ⟨w0, w0'⟩ := v hr hr' h0 h0'
    obtain ⟨w1, w1'⟩ := v hr hr' h1 h1'
    refine of_chart' hw corner_r ⟨16 * (s * r), 8 * s / r, m / r, r * c0, r * c1⟩ ?_ (by show 0 < 16 * (s * r); positivity) ?_ ?_
    · decide
    · refine in_box ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> constructor <;> linarith
    · simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `μ` or `Q` is the largest. -/
theorem two {s m k r c0 c1 c2 : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm : -1 ≤ m ∧ m ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (h0 : -1 ≤ c0 ∧ c0 ≤ 1)
    (h1 : -1 ≤ c1 ∧ c1 ≤ 1) (h2 : -1 ≤ c2 ∧ c2 ≤ 1) (hmk : m = 1 ∨ m = -1 ∨ k = 1) (h : (c0 = 1 ∨ c0 = -1) ∨ (c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1)) :
    NoPassage x w (s * m) (8 * s ^ 2 * k) (8 * s ^ 2 * (r * c0)) (8 * s ^ 2 * (r * c1)) (s * (r * c2)) := by
  obtain ⟨hm, hm'⟩ := hm
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rcases hmk with rfl | rfl | rfl <;> rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · refine of_chart' hw two_mp_xp ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mp_xm ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mp_yp ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mp_ym ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine (of_chart hw two_mp_zp ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_).elim (fun ⟨R, hR, h⟩ => ?_) id
    any_goals chart_side
    obtain rfl := List.mem_singleton.mp hR
    simp [sumR, Mono.val, mon] at h
    refine near_curve hw hs hs' hm' hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  · refine of_chart' hw two_mp_zm ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mm_xp ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mm_xm ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mm_yp ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mm_ym ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mm_zp ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_mm_zm ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_k_xp ⟨16 * s, m, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_k_xm ⟨16 * s, m, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_k_yp ⟨16 * s, m, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' hw two_k_ym ⟨16 * s, m, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine (of_chart hw two_k_zp ⟨16 * s, m, r, c0, c1⟩ ?_ ?_ ?_ ?_).elim (fun ⟨R, hR, h⟩ => ?_) id
    any_goals chart_side
    obtain rfl := List.mem_singleton.mp hR
    simp [sumR, Mono.val, mon] at h
    simpa using corner hw hs hs' h.1 hm' hr hr' ⟨h0, h0'⟩ ⟨h1, h1'⟩
  · refine of_chart' hw two_k_zm ⟨16 * s, m, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side

theorem case_B {μ Q a b d : ℝ} (hμ : |μ| ≤ 5 / 64) (hQ : 0 ≤ Q) (hQ' : Q ≤ 8 * (5 / 64) ^ 2) (ha : |a| ≤ 8 * (5 / 64) ^ 2) (hb : |b| ≤ 8 * (5 / 64) ^ 2) (hd : |d| ≤ 5 / 64) :
    NoPassage x w μ Q a b d := by
  -- `q x` is the size of a coordinate that counts as a square
  let q : ℝ → ℝ := fun x => √(|x| / 8)
  have q0 : ∀ x, 0 ≤ q x := fun x => Real.sqrt_nonneg _
  have q2 : ∀ x, |x| = 8 * q x ^ 2 := fun x => by rw [Real.sq_sqrt (by positivity)]; ring
  have q5 : ∀ {x}, |x| ≤ 8 * (5 / 64) ^ 2 → q x ≤ 5 / 64 := fun h => Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have sq : ∀ {x s : ℝ}, q x ≤ s → 0 < s → |x / (8 * s ^ 2)| ≤ 1 := fun {x s} h hs => by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * s ^ 2), div_le_one (by positivity), q2]
    have := pow_le_pow_left₀ (q0 x) h 2
    linarith
  have li : ∀ {x s : ℝ}, |x| ≤ s → 0 < s → |x / s| ≤ 1 := fun {x s} h hs => by rwa [abs_div, abs_of_pos hs, div_le_one hs]
  have pm : ∀ {x y : ℝ}, |x| = y → 0 < y → x / y = 1 ∨ x / y = -1 := fun {x y} h hy => by
    rcases abs_choice x with e | e
    · left; rw [← h, e, div_self]; rw [e] at h; rw [h]; exact hy.ne'
    · right; rw [div_eq_iff hy.ne', ← h, e]; ring
  have sp : ∀ {x s : ℝ}, q x = s → 0 < s → x / (8 * s ^ 2) = 1 ∨ x / (8 * s ^ 2) = -1 := fun {x s} h hs => pm (by rw [q2, h]) (by positivity)
  have hQ'' : |Q| ≤ 8 * (5 / 64) ^ 2 := by rwa [abs_of_nonneg hQ]
  set S₀ := max |μ| (q Q) with e₀
  set S := max |d| (max (q a) (q b)) with e
  have hS₀ : S₀ ≤ 5 / 64 := max_le hμ (q5 hQ'')
  have hS : S ≤ 5 / 64 := max_le hd (max_le (q5 ha) (q5 hb))
  have d1 : |d| ≤ S := le_max_left _ _
  have a1 : q a ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have b1 : q b ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have μ1 : |μ| ≤ S₀ := le_max_left _ _
  have Q1 : q Q ≤ S₀ := le_max_right _ _
  rcases le_or_gt S₀ S with h | h
  · rcases ((abs_nonneg d).trans d1).eq_or_lt with z | z
    · have z' : ∀ {x}, q x ≤ S → x = 0 := fun {x} h => by
        have : q x = 0 := le_antisymm (h.trans z.ge) (q0 x)
        exact abs_eq_zero.mp (by rw [q2, this]; ring)
      obtain rfl := z' a1
      obtain rfl := z' b1
      obtain rfl : d = 0 := abs_nonpos_iff.mp (d1.trans z.ge)
      exact noPassage_one _ _
    · have := one hw z hS (abs_le.mp (li (μ1.trans h) z)) ⟨div_nonneg hQ (by positivity), (abs_le.mp (sq (Q1.trans h) z)).2⟩ (abs_le.mp (sq a1 z)) (abs_le.mp (sq b1 z))
        (abs_le.mp (li d1 z)) (by
          rcases max_choice |d| (max (q a) (q b)) with g | g
          · exact .inr (.inr (pm (e.trans g).symm z))
          · rcases max_choice (q a) (q b) with g' | g'
            · exact .inl (sp ((e.trans g).trans g').symm z)
            · exact .inr (.inl (sp ((e.trans g).trans g').symm z)))
      convert this using 1 <;> field_simp
  · have z : 0 < S₀ := ((abs_nonneg d).trans d1).trans_lt h
    obtain ⟨r, c, hr, hr', hc, i, hi⟩ := polar ![a / (8 * S₀ ^ 2), b / (8 * S₀ ^ 2), d / S₀] (m := 1) (by
      intro i; fin_cases i
      exacts [sq (a1.trans h.le) z, sq (b1.trans h.le) z, li (d1.trans h.le) z])
    obtain ⟨f0, g0, -⟩ := hc 0
    obtain ⟨f1, g1, -⟩ := hc 1
    obtain ⟨f2, g2, -⟩ := hc 2
    simp only [Matrix.cons_val] at f0 f1 f2
    have := two hw z hS₀ (abs_le.mp (li μ1 z)) ⟨div_nonneg hQ (by positivity), (abs_le.mp (sq Q1 z)).2⟩ hr hr' g0 g1 g2 (by
        rcases max_choice |μ| (q Q) with g | g
        · rcases pm (e₀.trans g).symm z with g | g
          exacts [.inl g, .inr (.inl g)]
        · refine .inr (.inr ((sp (e₀.trans g).symm z).resolve_right fun h => ?_))
          have : 0 ≤ Q / (8 * S₀ ^ 2) := by positivity
          linarith) (by
        fin_cases i
        exacts [.inl hi, .inr (.inl hi), .inr (.inr hi)])
    rw [← f0, ← f1, ← f2] at this
    convert this using 1 <;> field_simp

/-! ### The region -/

/-- The inequalities for case A, times the denominator of `μ`. -/
theorem near_line {p z : ℝ} (hp : 36 / 100 ≤ p) (hp' : p ≤ 1 / 2) (hz : 0 ≤ 73295 - 230400 * p + 262144 * z) (hz' : 0 ≤ -63055 + 230400 * p - 262144 * z) :
    w * p - 1 ≤ 2 * (z * (w + p)) ∧ 2 * (z * (w + p)) ≤ 3 * (w * p - 1) := by
  have w1 : 33829 / 10000 ≤ w := by linarith [hw.lo]
  have w2 : w ≤ 33830 / 10000 := by linarith [hw.hi]
  have hD : 0 < w + p := by linarith
  have h1 : (230400 * p - 73295) / 262144 * (w + p) ≤ z * (w + p) := by gcongr; linarith
  have h2 : z * (w + p) ≤ (230400 * p - 63055) / 262144 * (w + p) := by gcongr; linarith
  have a4 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr w1)
  have a5 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr w2)
  have a6 := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr w1)
  have a7 := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr w2)
  have a0 := mul_self_nonneg (p - 36 / 100)
  have a1 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')
  constructor <;> linarith

omit hw in
/-- The pose of the region in the coordinates of the charts. The rotation of `turnedVert` has the cosine `w r` and the sine `r`. -/
theorem passage_coordinates {p q u v z r : ℝ} (hr : r = 1 / √(w ^ 2 + 1)) (hD : 0 < w + p)
    (h : NoPassage x w ((w * p - 1) / (w + p)) (74 / 75 * (q / (r * (w + p)))) (75 / 74 * (r * (w * u + v))) (75 / 74 * (r * (w * v - u))) z) :
    ¬ Passage (vert x w) ![1, p, q] 1 ![u, v, z] := by
  intro hp
  have hr0 : 0 < r := by rw [hr]; positivity
  have hw : w / √(w ^ 2 + 1) = w * r := by rw [hr]; ring
  have hcs : (w * r) ^ 2 + r ^ 2 = 1 := by
    rw [hr]; field_simp; rw [Real.sq_sqrt (by positivity)]
  have hn : view ((w * p - 1) / (w + p)) (74 / 75 * (q / (r * (w + p)))) = (74 / 25 / (r * (w + p))) • rotz (w * r) r ![1, p, q] := by
    funext i; fin_cases i <;> simp [view, rotz] <;> field_simp; ring
  have hu : rot (75 / 74 * (r * (w * u + v))) (75 / 74 * (r * (w * v - u))) z = (1 : ℝ) • rotz (w * r) r ![u, v, z] := by
    rw [one_smul]
    funext i; fin_cases i <;> simp [rot, rotz] <;> ring
  refine h ?_
  rw [hn, hu]
  have h1 := passage_reindex (W := turnedVert x w) (fun j => j.cast (List.length_map _)) (fun j => by rw [turnedVert, hw, ← hr]) (fun i => ⟨i.cast (List.length_map _).symm, rfl⟩)
    (passage_rotz hcs hp)
  simpa using passage_scale (c := 74 / 25 / (r * (w + p))) (k := 1) (by positivity) one_ne_zero h1

/-- **No pose near the ties is a passage.** The region is the one that the main certificate leaves out. -/
theorem tube_noPassage {p q u v z : ℝ} (hp : 1 / 4 ≤ p) (hp' : p ≤ 1 / 2) (hq : 0 ≤ q) (hq' : q ≤ 5 / 256) (hu : |u| ≤ 1 / 64) (hv : |v| ≤ 1 / 64)
    (hz : 0 ≤ 73295 - 230400 * p + 262144 * z) (hz' : 0 ≤ -63055 + 230400 * p - 262144 * z) : ¬ Passage (vert x w) ![1, p, q] 1 ![u, v, z] := by
  have w1 : 33829 / 10000 ≤ w := by linarith [hw.lo]
  have w2 : w ≤ 33830 / 10000 := by linarith [hw.hi]
  obtain ⟨r1, r2⟩ := hw.root_bounds
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / √(w ^ 2 + 1) := ⟨_, rfl⟩
  rw [← hr] at r1 r2
  have p1 : 0 ≤ (p - 1 / 4) * (w - 33829 / 10000) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (p - 1 / 4) * (33830 / 10000 - w) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  have hD : 36329 / 10000 ≤ w + p := by linarith
  have hD0 : 0 < w + p := by linarith
  have hr0 : 0 < r := by linarith
  refine passage_coordinates hr hD0 ?_
  have hab : ∀ {y : ℝ}, |y| ≤ 1 / 64 * (w + 1) → |75 / 74 * (r * y)| ≤ 1968 / 100000 := fun {y} h => by
    rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos (by norm_num : (0 : ℝ) < 75 / 74)]
    calc 75 / 74 * (r * |y|) ≤ 75 / 74 * (28348 / 100000 * (1 / 64 * (33830 / 10000 + 1))) := by gcongr; exacts [by linarith, h.trans (by linarith)]
      _ ≤ _ := by norm_num
  have ha : |75 / 74 * (r * (w * u + v))| ≤ 1968 / 100000 := hab (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hb : |75 / 74 * (r * (w * v - u))| ≤ 1968 / 100000 := hab (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hQ : 0 ≤ 74 / 75 * (q / (r * (w + p))) := by positivity
  have hQ' : 74 / 75 * (q / (r * (w + p))) ≤ 188 / 10000 := by
    calc 74 / 75 * (q / (r * (w + p))) ≤ 74 / 75 * (5 / 256 / (28347 / 100000 * (36329 / 10000))) := by gcongr; linarith
      _ ≤ _ := by norm_num
  obtain ⟨μ, eμ⟩ : ∃ μ, μ = (w * p - 1) / (w + p) := ⟨_, rfl⟩
  have hμ : μ * (w + p) = w * p - 1 := by rw [eμ]; field_simp
  rw [← eμ]
  have le : ∀ {c d : ℝ}, c * (w + p) ≤ d * (w + p) → c ≤ d := fun h => le_of_mul_le_mul_right h hD0
  rcases le_total μ (15 / 256) with h | h
  · have hp2 : p ≤ 361 / 1000 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right h hD0.le
      have : 0 ≤ (p - 361 / 1000) * (w - 33829 / 10000) := mul_nonneg (by linarith) (by linarith)
      linarith
    exact case_B hw (abs_le.mpr ⟨le (by linarith), by linarith⟩) hQ (by linarith) (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h2 : (15 / 256) ^ 2 ≤ μ ^ 2 := by gcongr
    have hp2 : 36 / 100 ≤ p := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right h hD0.le
      have : 0 ≤ (36 / 100 - p) * (33830 / 10000 - w) := mul_nonneg (by linarith) (by linarith)
      linarith
    have ⟨k1, k2⟩ := near_line hw hp2 hp' hz hz'
    have k1 : μ ≤ 2 * z := le (by linarith)
    have k2 : 2 * z ≤ 3 * μ := le (by linarith)
    exact case_A hw (by linarith) (le (by linarith)) hQ (by linarith) (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)

end

end CompactSnubCube.Curve

end
