module

public import CompactSnubCube.Charts
public import Compact.Leaf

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

namespace CompactSnubCube

open Compact Compact.Field Compact.Local
open scoped Matrix

variable {t : ℝ}

instance : Nonempty (Fin points.length) := ⟨⟨0, by decide⟩⟩

theorem noPassage_one (μ Q : ℝ) : NoPassage t μ Q 0 0 0 := by
  have : rot t 0 0 0 = 0 := by funext i; fin_cases i <;> simp [rot]
  unfold NoPassage; rw [this]; exact not_passage_identity _ _

/-! ### How to use a chart -/

theorem in_box {den : V5 ℕ} {lo hi : V5 ℤ} {x : V5 ℝ} (h0 : (lo.x0 : ℝ) ≤ den.x0 * x.x0 ∧ (den.x0 : ℝ) * x.x0 ≤ hi.x0) (h1 : (lo.x1 : ℝ) ≤ den.x1 * x.x1 ∧ (den.x1 : ℝ) * x.x1 ≤ hi.x1)
    (h2 : (lo.x2 : ℝ) ≤ den.x2 * x.x2 ∧ (den.x2 : ℝ) * x.x2 ≤ hi.x2) (h3 : (lo.x3 : ℝ) ≤ den.x3 * x.x3 ∧ (den.x3 : ℝ) * x.x3 ≤ hi.x3)
    (h4 : (lo.x4 : ℝ) ≤ den.x4 * x.x4 ∧ (den.x4 : ℝ) * x.x4 ≤ hi.x4) : In den lo hi x := by
  intro i; fin_cases i <;> assumption

/-- A chart with regions, where the values of the coordinates are given. -/
theorem of_chart (ht : t ^ 3 = t ^ 2 + t + 1) {v0 r0 : ℕ} {m q a b : Mono} {d : List Mono} {S : Dims} {regs : List (List (List Mono))} {lo hi : V5 ℤ}
    (h : (chart v0 r0 m q a b d S regs).Ok lo hi) (x : V5 ℝ) {μ Q α β δ : ℝ} (hv : 0 < v0 ∧ 0 < r0 ∧ lo.x0 = 0 ∧ 0 < S.den.x0) (hs : 0 < x.x0) (hx : In S.den lo hi x)
    (e : m.val x / v0 = μ ∧ q.val x / (3 * v0) = Q ∧ 3 * a.val x / r0 = α ∧ 3 * b.val x / r0 = β ∧ sumR d x / r0 = δ) : (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ sumR p x) ∨ NoPassage t μ Q α β δ := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  have hd : (0 : ℝ) < S.den.x0 := by exact_mod_cast hv.2.2.2
  exact chart_noPassage ht h hv.1 hv.2.1 hx (by rw [hv.2.2.1, Int.cast_zero]; exact mul_pos hd hs) hs

/-- The same without regions. -/
theorem of_chart' (ht : t ^ 3 = t ^ 2 + t + 1) {v0 r0 : ℕ} {m q a b : Mono} {d : List Mono} {S : Dims} {lo hi : V5 ℤ}
    (h : (chart v0 r0 m q a b d S).Ok lo hi) (x : V5 ℝ) {μ Q α β δ : ℝ} (hv : 0 < v0 ∧ 0 < r0 ∧ lo.x0 = 0 ∧ 0 < S.den.x0) (hs : 0 < x.x0) (hx : In S.den lo hi x)
    (e : m.val x / v0 = μ ∧ q.val x / (3 * v0) = Q ∧ 3 * a.val x / r0 = α ∧ 3 * b.val x / r0 = β ∧ sumR d x / r0 = δ) : NoPassage t μ Q α β δ :=
  (of_chart ht h x hv hs hx e).resolve_left (by simp)

/-- The conditions for a point of a chart: numbers, the box, and the values of the coordinates. -/
macro "chart_side" : tactic => `(tactic| first
  | decide
  | (show (0 : ℝ) < 16 * _; linarith)
  | (refine in_box ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> constructor <;> linarith)
  | (simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring))

/-! ### The largest coordinate -/

/-- Some numbers are `r` times numbers in `[-1, 1]`, one of which is 1 or -1. -/
theorem polar {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → ℝ) {m : ℝ} (h : ∀ i, |A i| ≤ m) :
    ∃ (r : ℝ) (c : ι → ℝ), 0 ≤ r ∧ r ≤ m ∧ (∀ i, A i = r * c i ∧ (-1 ≤ c i ∧ c i ≤ 1) ∧ (0 ≤ A i → 0 ≤ c i)) ∧ ∃ i, c i = 1 ∨ c i = -1 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |A i|
  rcases (abs_nonneg (A i)).eq_or_lt with h0 | h0
  · refine ⟨0, fun _ => 1, le_rfl, h0.trans_le (h i), fun j => ⟨?_, by norm_num, fun _ => zero_le_one⟩, i, .inl rfl⟩
    rw [zero_mul]; exact abs_nonpos_iff.mp ((hi j).trans h0.ge)
  · refine ⟨|A i|, fun j => A j / |A i|, h0.le, h i, fun j => ⟨by field_simp, abs_le.mp ?_, fun h => div_nonneg h h0.le⟩, i, ?_⟩
    · rw [abs_div, abs_abs]; exact (div_le_one h0).mpr (hi j)
    · rcases abs_cases (A i) with ⟨e, _⟩ | ⟨e, _⟩
      · left; show A i / |A i| = 1; rw [e, div_self (by rw [← e]; exact h0.ne')]
      · right; show A i / |A i| = -1; rw [e, div_neg, div_self (by intro h; simp [h] at h0)]

/-! ### Case A: near the curve -/

section
variable (ht : t ^ 3 = t ^ 2 + t + 1)
include ht

theorem tie {s r c0 c1 c2 c3 : ℝ} (hs : 0 < s) (hs' : s ≤ 3 / 16) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (h0 : 0 ≤ c0 ∧ c0 ≤ 1) (h1 : -1 ≤ c1 ∧ c1 ≤ 1) (h2 : -1 ≤ c2 ∧ c2 ≤ 1)
    (h3 : -1 ≤ c3 ∧ c3 ≤ 1) (h : c0 = 1 ∨ (c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1) ∨ (c3 = 1 ∨ c3 = -1)) :
    NoPassage t s (12 * s ^ 2 * (r * c0)) (12 * s ^ 2 * (r * c1)) (12 * s ^ 2 * (r * c2)) (s + s * (r * c3)) := by
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  obtain ⟨h3, h3'⟩ := h3
  rcases h with rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · refine of_chart' ht tie_q ⟨16 * s, r, c3, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht tie_xp ⟨16 * s, r, c0, c2, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht tie_xm ⟨16 * s, r, c0, c2, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht tie_yp ⟨16 * s, r, c0, c1, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht tie_ym ⟨16 * s, r, c0, c1, c3⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht tie_zp ⟨16 * s, r, c0, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht tie_zm ⟨16 * s, r, c0, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side

theorem case_A {μ Q a b d : ℝ} (hμ : 0 < μ) (hμ' : μ ≤ 3 / 16) (hQ : 0 ≤ Q) (hQ' : Q ≤ 6 * μ ^ 2) (ha : |a| ≤ 6 * μ ^ 2) (hb : |b| ≤ 6 * μ ^ 2) (hd : |d - μ| ≤ μ / 2) :
    NoPassage t μ Q a b d := by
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
  have := tie ht hμ hμ' hr hr' ⟨s0, b0.2⟩ b1 b2 b3 (by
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
    NoPassage t (s * m) (8 * s ^ 2 * k) (8 * s ^ 2 * α) (8 * s ^ 2 * β) (s * δ) := by
  rcases hm.eq_or_lt with rfl | h0
  · obtain rfl : α = 0 := by linarith
    obtain rfl : β = 0 := by linarith
    obtain rfl : δ = 0 := by linarith
    simpa using noPassage_one _ _
  · have g := fun {x} (h : 0 ≤ x) => mul_nonneg (sq_nonneg s) h
    have g' := fun {x} (h : 0 ≤ x) => mul_nonneg hs.le h
    refine case_A ht (by positivity) (by nlinarith) (by positivity) (by linarith [g h3]) (abs_le.mpr ⟨by linarith [g h5], by linarith [g h4]⟩)
      (abs_le.mpr ⟨by linarith [g h7], by linarith [g h6]⟩) (abs_le.mpr ⟨by linarith [g' h1], by linarith [g' h2]⟩)

/-! ### Case B: near the end of the curve -/

/-- A coordinate of the rotation is the largest. -/
theorem one {s m k c0 c1 c2 : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm : -1 ≤ m ∧ m ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1) (h0 : -1 ≤ c0 ∧ c0 ≤ 1) (h1 : -1 ≤ c1 ∧ c1 ≤ 1) (h2 : -1 ≤ c2 ∧ c2 ≤ 1)
    (h : (c0 = 1 ∨ c0 = -1) ∨ (c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1)) : NoPassage t (s * m) (8 * s ^ 2 * k) (8 * s ^ 2 * c0) (8 * s ^ 2 * c1) (s * c2) := by
  obtain ⟨hm, hm'⟩ := hm
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · refine of_chart' ht one_xp ⟨16 * s, m, k, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht one_xm ⟨16 * s, m, k, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht one_yp ⟨16 * s, m, k, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht one_ym ⟨16 * s, m, k, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine (of_chart ht one_zp ⟨16 * s, m, k, c0, c1⟩ ?_ ?_ ?_ ?_).elim (fun ⟨R, hR, h⟩ => ?_) id
    any_goals chart_side
    obtain rfl := List.mem_singleton.mp hR
    simp [sumR, Mono.val, mon] at h
    refine near_curve ht hs hs' hm' hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  · refine of_chart' ht one_zm ⟨16 * s, m, k, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side

/-- The corner: `μ` and `d` are small, and `Q` is large. -/
theorem corner {s m r c0 c1 : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (h0 : -1 ≤ c0 ∧ c0 ≤ 1) (h1 : -1 ≤ c1 ∧ c1 ≤ 1) :
    NoPassage t (s * m) (8 * s ^ 2) (8 * s ^ 2 * (r * c0)) (8 * s ^ 2 * (r * c1)) (s * r) := by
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
    refine of_chart' ht corner_p ⟨128 * s ^ 2, m / (16 * s), r / (16 * s), 64 / 5 * s * c0, 64 / 5 * s * c1⟩ ?_ (by show 0 < 128 * s ^ 2; positivity) ?_ ?_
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
    refine of_chart' ht corner_t ⟨16 * (s * m), 8 * s / m, r / m, m * c0, m * c1⟩ ?_ (by show 0 < 16 * (s * m); positivity) ?_ ?_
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
    refine of_chart' ht corner_r ⟨16 * (s * r), 8 * s / r, m / r, r * c0, r * c1⟩ ?_ (by show 0 < 16 * (s * r); positivity) ?_ ?_
    · decide
    · refine in_box ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> constructor <;> linarith
    · simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `μ` or `Q` is the largest. -/
theorem two {s m k r c0 c1 c2 : ℝ} (hs : 0 < s) (hs' : s ≤ 5 / 64) (hm : -1 ≤ m ∧ m ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (h0 : -1 ≤ c0 ∧ c0 ≤ 1)
    (h1 : -1 ≤ c1 ∧ c1 ≤ 1) (h2 : -1 ≤ c2 ∧ c2 ≤ 1) (hmk : m = 1 ∨ m = -1 ∨ k = 1) (h : (c0 = 1 ∨ c0 = -1) ∨ (c1 = 1 ∨ c1 = -1) ∨ (c2 = 1 ∨ c2 = -1)) :
    NoPassage t (s * m) (8 * s ^ 2 * k) (8 * s ^ 2 * (r * c0)) (8 * s ^ 2 * (r * c1)) (s * (r * c2)) := by
  obtain ⟨hm, hm'⟩ := hm
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨h0, h0'⟩ := h0
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rcases hmk with rfl | rfl | rfl <;> rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
  · refine of_chart' ht two_mp_xp ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mp_xm ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mp_yp ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mp_ym ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine (of_chart ht two_mp_zp ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_).elim (fun ⟨R, hR, h⟩ => ?_) id
    any_goals chart_side
    obtain rfl := List.mem_singleton.mp hR
    simp [sumR, Mono.val, mon] at h
    refine near_curve ht hs hs' hm' hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  · refine of_chart' ht two_mp_zm ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mm_xp ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mm_xm ⟨16 * s, k, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mm_yp ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mm_ym ⟨16 * s, k, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mm_zp ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_mm_zm ⟨16 * s, k, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_k_xp ⟨16 * s, m, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_k_xm ⟨16 * s, m, r, c1, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_k_yp ⟨16 * s, m, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine of_chart' ht two_k_ym ⟨16 * s, m, r, c0, c2⟩ ?_ ?_ ?_ ?_ <;> chart_side
  · refine (of_chart ht two_k_zp ⟨16 * s, m, r, c0, c1⟩ ?_ ?_ ?_ ?_).elim (fun ⟨R, hR, h⟩ => ?_) id
    any_goals chart_side
    obtain rfl := List.mem_singleton.mp hR
    simp [sumR, Mono.val, mon] at h
    simpa using corner ht hs hs' h.1 hm' hr hr' ⟨h0, h0'⟩ ⟨h1, h1'⟩
  · refine of_chart' ht two_k_zm ⟨16 * s, m, r, c0, c1⟩ ?_ ?_ ?_ ?_ <;> chart_side

theorem case_B {μ Q a b d : ℝ} (hμ : |μ| ≤ 5 / 64) (hQ : 0 ≤ Q) (hQ' : Q ≤ 8 * (5 / 64) ^ 2) (ha : |a| ≤ 8 * (5 / 64) ^ 2) (hb : |b| ≤ 8 * (5 / 64) ^ 2) (hd : |d| ≤ 5 / 64) :
    NoPassage t μ Q a b d := by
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
    · have := one ht z hS (abs_le.mp (li (μ1.trans h) z)) ⟨div_nonneg hQ (by positivity), (abs_le.mp (sq (Q1.trans h) z)).2⟩ (abs_le.mp (sq a1 z)) (abs_le.mp (sq b1 z))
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
    have := two ht z hS₀ (abs_le.mp (li μ1 z)) ⟨div_nonneg hQ (by positivity), (abs_le.mp (sq Q1 z)).2⟩ hr hr' g0 g1 g2 (by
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

omit ht in
/-- The inequalities for case A, times the denominator of `μ`. -/
theorem near_line {p z : ℝ} (t1 : 18392 / 10000 < t) (t2 : t < 18393 / 10000) (hp : 36 / 100 ≤ p) (hp' : p ≤ 1 / 2) (hz : 0 ≤ 73295 - 230400 * p + 262144 * z)
    (hz' : 0 ≤ -63055 + 230400 * p - 262144 * z) :
    p * (t + 1) - (t - 1) ≤ 2 * (z * (t + 1 + p * (t - 1))) ∧ 2 * (z * (t + 1 + p * (t - 1))) ≤ 3 * (p * (t + 1) - (t - 1)) := by
  have hD : 0 < t + 1 + p * (t - 1) := by nlinarith
  have h1 : (230400 * p - 73295) / 262144 * (t + 1 + p * (t - 1)) ≤ z * (t + 1 + p * (t - 1)) := by gcongr; linarith
  have h2 : z * (t + 1 + p * (t - 1)) ≤ (230400 * p - 63055) / 262144 * (t + 1 + p * (t - 1)) := by gcongr; linarith
  have a1 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')
  have a2 := mul_nonneg a1 (sub_nonneg.mpr t1.le)
  have a3 := mul_nonneg a1 (sub_nonneg.mpr t2.le)
  have a4 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr t1.le)
  have a5 := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr t2.le)
  have a6 := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr t1.le)
  have a7 := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr t2.le)
  have a8 := mul_nonneg (mul_self_nonneg (p - 36 / 100)) (sub_nonneg.mpr t1.le)
  have a9 := mul_nonneg (mul_self_nonneg (p - 36 / 100)) (sub_nonneg.mpr t2.le)
  have a0 := mul_self_nonneg (p - 36 / 100)
  constructor <;> linarith

omit ht in
/-- The pose of the region in the coordinates of the charts. -/
theorem passage_coordinates {p q x y z D L : ℝ} (eD : D = t + 1 + p * (t - 1)) (eL : L = (t + 1) ^ 2 + (t - 1) ^ 2) (hD : 0 < D) (hL : 0 < L)
    (h : NoPassage t ((p * (t + 1) - (t - 1)) / D) (q * L / (3 * D)) (3 * (x * (t + 1) + y * (t - 1)) / L) (3 * (-x * (t - 1) + y * (t + 1)) / L) z) :
    ¬ Passage (vert t) ![1, p, q] 1 ![x, y, z] := by
  intro hp
  have hn : view t ((p * (t + 1) - (t - 1)) / D) (q * L / (3 * D)) = (L / D) • ![1, p, q] := by
    funext i; fin_cases i
    · show t + 1 - (p * (t + 1) - (t - 1)) / D * (t - 1) = L / D * 1
      field_simp; rw [eD, eL]; ring
    · show t - 1 + (p * (t + 1) - (t - 1)) / D * (t + 1) = L / D * p
      field_simp; rw [eD, eL]; ring
    · show 3 * (q * L / (3 * D)) = L / D * q
      field_simp
  have hu : rot t (3 * (x * (t + 1) + y * (t - 1)) / L) (3 * (-x * (t - 1) + y * (t + 1)) / L) z = (1 : ℝ) • ![x, y, z] := by
    rw [one_smul]
    funext i; fin_cases i
    · show (3 * (x * (t + 1) + y * (t - 1)) / L * (t + 1) - 3 * (-x * (t - 1) + y * (t + 1)) / L * (t - 1)) / 3 = x
      field_simp; rw [eL]; ring
    · show (3 * (x * (t + 1) + y * (t - 1)) / L * (t - 1) + 3 * (-x * (t - 1) + y * (t + 1)) / L * (t + 1)) / 3 = y
      field_simp; rw [eL]; ring
    · rfl
  refine h ?_
  rw [hn, hu]
  simpa using passage_scale (c := L / D) (k := 1) (by positivity) one_ne_zero hp

/-- **No pose near the ties is a passage.** The region is the one that the main certificate leaves out. -/
theorem tube_noPassage {p q x y z : ℝ} (hp : 1 / 4 ≤ p) (hp' : p ≤ 1 / 2) (hq : 0 ≤ q) (hq' : q ≤ 5 / 256) (hx : |x| ≤ 1 / 64) (hy : |y| ≤ 1 / 64)
    (hz : 0 ≤ 73295 - 230400 * p + 262144 * z) (hz' : 0 ≤ -63055 + 230400 * p - 262144 * z) : ¬ Passage (vert t) ![1, p, q] 1 ![x, y, z] := by
  have t1 : 18392 / 10000 < t := by nlinarith [sq_nonneg (t + 1), sq_nonneg t]
  have t2 : t < 18393 / 10000 := by nlinarith [sq_nonneg (t + 1), sq_nonneg t]
  have p1 : 0 ≤ (p - 1 / 4) * (t - 18392 / 10000) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (p - 1 / 4) * (18393 / 10000 - t) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  obtain ⟨y1, y2⟩ := abs_le.mp hy
  -- the denominator of `μ`, and the square of the length of `X`
  obtain ⟨D, eD⟩ : ∃ D, D = t + 1 + p * (t - 1) := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ L, L = (t + 1) ^ 2 + (t - 1) ^ 2 := ⟨_, rfl⟩
  have hD : 3049 / 1000 < D := by linarith
  have hL1 : 8765 / 1000 < L := by nlinarith
  have hL2 : L < 8767 / 1000 := by nlinarith
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  refine passage_coordinates eD eL hD0 hL0 ?_
  have hab : ∀ {v : ℝ}, |v| ≤ 1 / 64 * (2 * t) → |3 * v / L| ≤ 1968 / 100000 := fun {v} h => by
    rw [abs_div, abs_of_pos hL0, abs_mul, div_le_iff₀ hL0, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have ha : |3 * (x * (t + 1) + y * (t - 1)) / L| ≤ 1968 / 100000 := hab (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hb : |3 * (-x * (t - 1) + y * (t + 1)) / L| ≤ 1968 / 100000 := hab (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hQ : 0 ≤ q * L / (3 * D) := by positivity
  have hQ' : q * L / (3 * D) ≤ 188 / 10000 := by
    have : q * L ≤ 5 / 256 * (8767 / 1000) := by gcongr
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨μ, eμ⟩ : ∃ μ, μ = (p * (t + 1) - (t - 1)) / D := ⟨_, rfl⟩
  have hμ : μ * D = p * (t + 1) - (t - 1) := by rw [eμ]; field_simp
  rw [← eμ]
  have le : ∀ {c d : ℝ}, c * D ≤ d * D → c ≤ d := fun h => le_of_mul_le_mul_right h hD0
  rcases le_total μ (15 / 256) with h | h
  · have hp2 : p ≤ 361 / 1000 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right h hD0.le
      have : 0 ≤ (p - 361 / 1000) * (t - 18392 / 10000) := mul_nonneg (by linarith) (by linarith)
      linarith
    exact case_B ht (abs_le.mpr ⟨le (by linarith), by linarith⟩) hQ (by linarith) (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h2 : (15 / 256) ^ 2 ≤ μ ^ 2 := by gcongr
    have hp2 : 36 / 100 ≤ p := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right h hD0.le
      have : 0 ≤ (36 / 100 - p) * (18393 / 10000 - t) := mul_nonneg (by linarith) (by linarith)
      linarith
    have ⟨k1, k2⟩ := near_line t1 t2 hp2 hp' hz hz'
    rw [← eD] at k1 k2
    have k1 : μ ≤ 2 * z := le (by linarith)
    have k2 : 2 * z ≤ 3 * μ := le (by linarith)
    exact case_A ht (by linarith) (le (by linarith)) hQ (by linarith) (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)

end

end CompactSnubCube

end
