module

public import Compact.FieldForm

@[expose] public section

/-!
# The snub cube near its ties: the form of the charts

The vertices are those of Wikipedia's snub cube times `t`, where `t³ = t² + t + 1`: `(±t, ±1, ±t²)` and so on. There is a curve of poses where the two shadows touch, and there is no room
in any direction. It ends at the view `X = (t + 1, t - 1, 0)` with the rotation 1, and consists of the views `X + μ E` with the rotations by the quaternions `1 + μ e_z`, where
`E = (1 - t, t + 1, 0)`. Near the curve all charts use these coordinates:

* the view `X + μ E + 3 Q e_z`, and
* the quaternion `1 + a X / 3 + b E / 3 + d e_z`.

In a chart, `μ`, `3 Q`, `a / 3`, `b / 3` and `d` are polynomials in the variables of the chart; `search/compact/charts/snub-cube.field` has them. `chart_noPassage` is the statement for all
charts.
-/

namespace CompactSnubCube

open Compact Compact.Field Compact.Local
open scoped Matrix

/-- The vertices, in the order of the integer lists in `Solid.lean`. -/
def points : List Field.Pt :=
  let t : Elt := (0, 1, 0); let t' : Elt := (0, -1, 0); let o : Elt := (1, 0, 0); let o' : Elt := (-1, 0, 0); let s : Elt := (0, 0, 1); let s' : Elt := (0, 0, -1)
  [(t, o, s'), (t, o', s), (t', o, s), (t', o', s'), (t, s, o), (t, s', o'), (t', s, o'), (t', s', o), (o, t, s), (o, t', s'), (o', t, s'), (o', t', s),
   (o, s, t'), (o, s', t), (o', s, t), (o', s', t'), (s, t, o'), (s, t', o), (s', t, o), (s', t', o'), (s, o, t), (s, o', t'), (s', o, t'), (s', o', t)]

/-- A chart: `v₀ μ`, `3 v₀ Q`, `r₀ a / 3`, `r₀ b / 3` and `r₀ d` are given. -/
def chart (v0 r0 : ℕ) (μ Q a b d : List Mono) (S : Dims) (regs : List (List (List Mono)) := []) : Field.Chart where
  F := tribonacci
  vs := points
  vm := 3
  b0 := ((1, 1, 0), (-1, 1, 0), (0, 0, 0))
  b1 := ((1, -1, 0), (1, 1, 0), (0, 0, 0))
  b2 := ((0, 0, 0), (0, 0, 0), (1, 0, 0))
  n0 := ⟨⟨0, 0, 0, 0, 0⟩, (v0, v0, 0)⟩ :: times μ 1 (-1)
  n1 := ⟨⟨0, 0, 0, 0, 0⟩, (-v0, v0, 0)⟩ :: times μ 1 1
  n2 := times Q 1 0
  q := [⟨⟨0, 0, 0, 0, 0⟩, (r0, 0, 0)⟩]
  u0 := times a 1 1 ++ times b 1 (-1)
  u1 := times a (-1) 1 ++ times b 1 1
  u2 := times d 1 0
  dn := S.dn
  du := S.du
  dr := S.dr
  regs := regs.map (·.map (times · 1 0))
  br := S.br
  den := S.den
  B := S.B
  d := (S.dn.add (S.du.add S.du)).add (Deg.s S.E)
  E := S.E

variable {t : ℝ}

/-- The view `X + μ E + 3 Q e_z`. -/
def view (t μ Q : ℝ) : Fin 3 → ℝ := ![t + 1 - μ * (t - 1), t - 1 + μ * (t + 1), 3 * Q]
/-- The vector part of the quaternion, `a X / 3 + b E / 3 + d e_z`. -/
noncomputable def rot (t a b d : ℝ) : Fin 3 → ℝ := ![(a * (t + 1) - b * (t - 1)) / 3, (a * (t - 1) + b * (t + 1)) / 3, d]

/-- The vertices as real vectors. -/
noncomputable def vert (t : ℝ) (j : Fin points.length) : Fin 3 → ℝ := Pt.val t points[j]

/-- The pose isn't a passage. -/
def NoPassage (t μ Q a b d : ℝ) : Prop := ¬ Passage (vert t) (view t μ Q) 1 (rot t a b d)

/-- **The charts.** The pose isn't a passage, or it is in a region that is treated elsewhere. -/
theorem chart_noPassage (ht : t ^ 3 = t ^ 2 + t + 1) {v0 r0 : ℕ} {μ Q a b d : List Mono} {S : Dims} {regs : List (List (List Mono))} {lo hi : V5 ℤ}
    (h : (chart v0 r0 μ Q a b d S regs).Ok lo hi) (hv : 0 < v0) (hr : 0 < r0) {x : V5 ℝ} (hx : In S.den lo hi x) (h0 : lo.x0 < S.den.x0 * x.x0) (hs : 0 < x.x0) :
    (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ sumR p x) ∨ NoPassage t (sumR μ x / v0) (sumR Q x / (3 * v0)) (3 * sumR a x / r0) (3 * sumR b x / r0) (sumR d x / r0) := by
  have hv' : (v0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hr' : (r0 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  refine (Field.Chart.noPassage_of_test (tribonacci_is ht) h hx h0 hs fun m hm => absurd hm (by simp [chart])).imp ?_ fun h hp => h ?_
  · rintro ⟨_, hR', h⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hR'
    exact ⟨R, hR, fun p hp => by simpa [evR_times] using h _ (List.mem_map_of_mem hp)⟩
  · have m0 : mon x ⟨0, 0, 0, 0, 0⟩ = 1 := by simp [mon]
    have hn : (chart v0 r0 μ Q a b d S regs).nR t x = (v0 : ℝ) • view t (sumR μ x / v0) (sumR Q x / (3 * v0)) := by
      funext i; fin_cases i <;> simp [Field.Chart.nR, chart, evR, evR_times, m0, Elt.val, view] <;> field_simp <;> ring
    have hq : (chart v0 r0 μ Q a b d S regs).qR t x = r0 * 1 := by simp [Field.Chart.qR, chart, evR, m0, Elt.val]
    have hu : (chart v0 r0 μ Q a b d S regs).uR t x = (r0 : ℝ) • rot t (3 * sumR a x / r0) (3 * sumR b x / r0) (sumR d x / r0) := by
      funext i; fin_cases i <;> simp [Field.Chart.uR, chart, evR_append, evR_times, rot] <;> field_simp <;> ring
    rw [hn, hq, hu]
    exact passage_scale hv' hr' hp

end CompactSnubCube

end
