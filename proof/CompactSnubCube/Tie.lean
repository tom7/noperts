module

public import Compact.FieldForm
public import Compact.FieldHull

@[expose] public section

/-!
# The snub cube near its ties: the form of the charts

The solids are those of `SnubCube/CurveDefinition.lean`: the vertices are `(±x, ±1, ±w)` and so on, with `x = (w + 1) / (w - 1)`, so `x w = x + w + 1`. The snub cube has `w = t²` and
`x = t`, where `t³ = t² + t + 1`.

**The tie.** Let `h = √(w² + 1)` and `s = (x + w) / h`. Rotate the solid about the third axis, so that `(w, 1, 0) / h` becomes `(1, 0, 0)`: `(a, b, c) ↦ ((w a + b) / h, (w b - a) / h, c)`.
* `(-1, w, x)` and `(1, -w, x)` become `(0, h, x)` and `(0, -h, x)`.
* `(1, x, w)`, `(x, -1, w)`, `(-1, -x, w)` and `(-x, 1, w)` become `(s, s, w)`, `(s, -s, w)`, `(-s, -s, w)` and `(-s, s, w)`, because `w x - 1 = x + w`.

From the direction `(cos θ, sin θ, 0)`, the shadow of `(a, b, c)` is `(b cos θ - a sin θ, c)`. The reflection `a ↦ -a` permutes these six points and exchanges `θ` and `-θ`. So the shadows
from `θ` and `-θ` have the corners `(±h cos θ, x)` and `(±s (cos θ + |sin θ|), w)` in common, for every small `θ`, and both reach from the height `-w` to `w`. For `θ ≠ 0` they are different,
and one is inside the other, without room in any direction. With another `x` the top corners are different.

**The rotation.** With `μ = tan θ`, this is the view `(1, μ, 0)` and the rotation by the quaternion `1 + μ e_z`. For the rotated solid neither depends on `w`, and the four coordinates
that are 0 (those of `(0, ±h, x)`, and of `(±h, 0, x)`) stay exactly 0. Near the ties all charts use these coordinates, with `r = 74 / 25`:
* the view `(r, r μ, 3 Q)`, and
* the quaternion `1 + (r a / 3, r b / 3, d)`.

In a chart, `μ`, `3 Q`, `a / 3`, `b / 3` and `d` are polynomials in the variables of the chart; `search/compact/charts/snub-cube-common.field` has them.

**Seven solids.** The coordinates of the rotated vertices are sums of `±` the seven numbers `y = (x / h, 1 / h, w / h, w² / h, x, 1, w)` (`Seven`; `w x / h` is `x / h + 1 / h + w / h`).
* The solid is linear in `y`: `P(∑ cₖ yₖ) = ∑ cₖ P(yₖ)`.
* For `w` near `t²`, `y = ∑ cₖ yₖ` with `cₖ ≥ 0`, for the seven integer vectors `yₖ` in `seven` (`between_lists`).
* Each `P(yₖ)` has the four zeros and the square `(±s, ±s, w)`, so it has the ties too.
* The conditions of a leaf are linear in the vertices. So a chart that is correct for all seven `P(yₖ)` is correct for the solid at `w` (`Compact/FieldHull.lean`).

`chart_noPassage` is the statement for all charts.
-/

namespace CompactSnubCube

open Compact Compact.Field Compact.Local
open scoped Matrix

/-- The numbers for the solid at `w`: `x w = x + w + 1`, and `w` is near `t² ≈ 3.38297577`. The interval is as large as the main certificate allows. -/
structure Near (x w : ℝ) : Prop where
  eq : x * w = x + w + 1
  lo : 338297551 / 10 ^ 8 ≤ w
  hi : w ≤ 33829773 / 10 ^ 7

theorem Near.x_bounds {x w : ℝ} (h : Near x w) : 183928621560 / 10 ^ 11 < x ∧ x < 183928684605 / 10 ^ 11 := by
  obtain ⟨e, h1, h2⟩ := h
  constructor <;> by_contra h' <;> push Not at h' <;> nlinarith

/-! ### The vertices -/

/-- The vertices, in the order of the integer lists in `Solid.lean`. The numbers in `Elt` are the coefficients of 1, `x` and `w`. -/
def points : List Field.Pt :=
  let t : Elt := (0, 1, 0); let t' : Elt := (0, -1, 0); let o : Elt := (1, 0, 0); let o' : Elt := (-1, 0, 0); let s : Elt := (0, 0, 1); let s' : Elt := (0, 0, -1)
  [(t, o, s'), (t, o', s), (t', o, s), (t', o', s'), (t, s, o), (t, s', o'), (t', s, o'), (t', s', o), (o, t, s), (o, t', s'), (o', t, s'), (o', t', s),
   (o, s, t'), (o, s', t), (o', s, t), (o', s', t'), (s, t, o'), (s, t', o), (s', t, o), (s', t', o'), (s, o, t), (s, o', t'), (s', o, t'), (s', o', t)]

/-- The value of an element. -/
def eltAt (x w : ℝ) (e : Elt) : ℝ := e.1 + e.2.1 * x + e.2.2 * w

/-- The vertices as real vectors. -/
def vert (x w : ℝ) (j : Fin points.length) : Fin 3 → ℝ := ![eltAt x w points[j].1, eltAt x w points[j].2.1, eltAt x w points[j].2.2]

/-- The numbers in the rotated vertices: `x`, 1, `w` and `w²` divided by `√(w² + 1)`, and `x`, 1 and `w`. -/
structure Seven (R : Type) where
  (xh oh wh sh xv ov wv : R)

/-- The coordinates of a rotated vertex `(a, b, c)`: `(w a + b) / √(w² + 1)`, `(w b - a) / √(w² + 1)` and `c`, where `x w = x + w + 1`. -/
def turned (y : Seven ℤ) (v : Field.Pt) : Field.Pt := ((timesW v.1 + plain v.2.1, 0, 0), (timesW v.2.1 - plain v.1, 0, 0), (v.2.2.1 * y.ov + v.2.2.2.1 * y.xv + v.2.2.2.2 * y.wv, 0, 0))
where
  plain (e : Elt) : ℤ := e.1 * y.oh + e.2.1 * y.xh + e.2.2 * y.wh
  timesW (e : Elt) : ℤ := e.1 * y.wh + e.2.1 * (y.xh + y.oh + y.wh) + e.2.2 * y.sh

/-- The integers for the seven solids. For each of them, one number of the list `(5213, 2834, 9589, 32441, 18392, 9999, 33829)` is larger by 6. -/
def seven : Fin 7 → Seven ℤ :=
  ![⟨5219, 2834, 9589, 32441, 18392, 9999, 33829⟩, ⟨5213, 2840, 9589, 32441, 18392, 9999, 33829⟩, ⟨5213, 2834, 9595, 32441, 18392, 9999, 33829⟩, ⟨5213, 2834, 9589, 32447, 18392, 9999, 33829⟩,
    ⟨5213, 2834, 9589, 32441, 18398, 9999, 33829⟩, ⟨5213, 2834, 9589, 32441, 18392, 10005, 33829⟩, ⟨5213, 2834, 9589, 32441, 18392, 9999, 33835⟩]

/-- The vertices of a solid. -/
def list (k : Fin 7) : List Field.Pt := points.map (turned (seven k))
/-- The other solids, for the charts. -/
def others : List (List Field.Pt) := [list 1, list 2, list 3, list 4, list 5, list 6]

/-- The solid at `w`, rotated. -/
noncomputable def turnedVert (x w : ℝ) (j : Fin (list 0).length) : Fin 3 → ℝ := rotz (w / √(w ^ 2 + 1)) (1 / √(w ^ 2 + 1)) (vert x w (j.cast (List.length_map _)))

/-! ### The solid is between the lists -/

/-- `1 / √(w² + 1)` with seven digits. -/
theorem Near.root_bounds {x w : ℝ} (h : Near x w) : 28347231 / 10 ^ 8 < 1 / √(w ^ 2 + 1) ∧ 1 / √(w ^ 2 + 1) < 28347246 / 10 ^ 8 := by
  have h1 := h.lo
  have h2 := h.hi
  have p : 0 < √(w ^ 2 + 1) := by positivity
  have hw : 0 < w := by linarith
  constructor
  · rw [lt_div_iff₀ p, mul_comm, ← lt_div_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ p, mul_comm, ← div_lt_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; nlinarith

theorem vN_list (k : Fin 7) (j : Fin (list 0).length) : Field.vN 0 (list k) j = Pt.val 0 (turned (seven k) points[(j.cast (List.length_map _) : Fin points.length)]) := by
  have h : (j : ℕ) < points.length := j.2.trans_eq (List.length_map _)
  have h' : (j : ℕ) < (list k).length := h.trans_eq (List.length_map _).symm
  unfold Field.vN
  rw [← List.getElem_eq_getD (h := h')]
  simp [list]
  rfl

/-- **The rotated solid is a combination of the seven integer solids.** -/
theorem between_lists {x w : ℝ} (h : Near x w) : Field.Chart.Between 0 (list 0 :: others) (turnedVert x w) := by
  obtain ⟨x1, x2⟩ := h.x_bounds
  obtain ⟨r1, r2⟩ := h.root_bounds
  have w1 := h.lo
  have w2 := h.hi
  unfold turnedVert
  set r := 1 / √(w ^ 2 + 1) with hr
  have hw : w / √(w ^ 2 + 1) = w * r := by rw [hr]; ring
  rw [hw]
  -- the seven numbers, and the weights
  set y : Fin 7 → ℝ := ![x * r, r, w * r, w ^ 2 * r, x, 1, w] with hy
  set b : Fin 7 → ℝ := ![5213, 2834, 9589, 32441, 18392, 9999, 33829] with hb
  set Y : ℝ := x * r + r + w * r + w ^ 2 * r + x + 1 + w with hY
  let c : Fin 7 → ℝ := fun k => (y k - b k * (Y / 112303)) / 6
  have a1 : 183928621560 / 10 ^ 11 * (28347231 / 10 ^ 8) ≤ x * r := by gcongr
  have a2 : x * r ≤ 183928684605 / 10 ^ 11 * (28347246 / 10 ^ 8) := by gcongr
  have b1 : 338297551 / 10 ^ 8 * (28347231 / 10 ^ 8) ≤ w * r := by gcongr
  have b2 : w * r ≤ 33829773 / 10 ^ 7 * (28347246 / 10 ^ 8) := by gcongr
  have c1 : (338297551 / 10 ^ 8) ^ 2 * (28347231 / 10 ^ 8) ≤ w ^ 2 * r := by gcongr
  have c2 : w ^ 2 * r ≤ (33829773 / 10 ^ 7) ^ 2 * (28347246 / 10 ^ 8) := by gcongr
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    fin_cases k <;> simp only [hy, hb, hY, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith
  refine ⟨c, hc, fun j => ?_⟩
  have e : ∀ k : Fin 7, Field.vN 0 (list 0 :: others)[k] j = Pt.val 0 (turned (seven k) points[(j.cast (List.length_map _) : Fin points.length)]) := by
    intro k
    rw [← vN_list]
    fin_cases k <;> rfl
  show _ = ∑ k : Fin 7, c k • Field.vN 0 (list 0 :: others)[k] j
  simp only [e, vert]
  generalize points[(j.cast (List.length_map _) : Fin points.length)] = v
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, c0, c1, c2⟩ := v
  have he := h.eq
  funext i
  rw [Finset.sum_apply, Fin.sum_univ_seven]
  fin_cases i <;> simp [rotz, eltAt, Pt.val, Elt.val, turned, turned.plain, turned.timesW, seven, c, hy, hb, hY]
  · linear_combination a1 * r * he
  · linear_combination b1 * r * he
  · ring

/-! ### The charts -/

/-- A chart: `v₀ μ`, `3 v₀ Q`, `r₀ a / 3`, `r₀ b / 3` and `r₀ d` are given. The view is multiplied by `25 v₀`, and the quaternion by `25 r₀`. -/
def chart (v0 r0 : ℕ) (μ Q a b d : List Mono) (S : Dims) (regs : List (List (List Mono)) := []) : Field.Chart where
  F := rational
  vs := list 0
  vm := 67189
  b0 := ((74, 0, 0), (0, 0, 0), (0, 0, 0))
  b1 := ((0, 0, 0), (74, 0, 0), (0, 0, 0))
  b2 := ((0, 0, 0), (0, 0, 0), (25, 0, 0))
  n0 := [⟨⟨0, 0, 0, 0, 0⟩, (74 * v0, 0, 0)⟩]
  n1 := times μ 74 0
  n2 := times Q 25 0
  q := [⟨⟨0, 0, 0, 0, 0⟩, (25 * r0, 0, 0)⟩]
  u0 := times a 74 0
  u1 := times b 74 0
  u2 := times d 25 0
  dn := S.dn
  du := S.du
  dr := S.dr
  regs := regs.map (·.map (times · 1 0))
  br := S.br
  den := S.den
  B := S.B
  d := (S.dn.add (S.du.add S.du)).add (Deg.s S.E)
  E := S.E

variable {x w : ℝ}

/-- The view `(r, r μ, 3 Q)`, where `r = 74 / 25`. -/
noncomputable def view (μ Q : ℝ) : Fin 3 → ℝ := ![74 / 25, 74 / 25 * μ, 3 * Q]
/-- The vector part of the quaternion, `(r a / 3, r b / 3, d)`. -/
noncomputable def rot (a b d : ℝ) : Fin 3 → ℝ := ![74 / 25 * a / 3, 74 / 25 * b / 3, d]

/-- The pose isn't a passage of the rotated solid. -/
def NoPassage (x w μ Q a b d : ℝ) : Prop := ¬ Passage (turnedVert x w) (view μ Q) 1 (rot a b d)

/-- **The charts.** The pose isn't a passage, or it is in a region that is treated elsewhere. -/
theorem chart_noPassage (h : Near x w) {v0 r0 : ℕ} {μ Q a b d : List Mono} {S : Dims} {regs : List (List (List Mono))} {lo hi : V5 ℤ}
    (hC : (chart v0 r0 μ Q a b d S regs).OkAll others lo hi) (hv : 0 < v0) (hr : 0 < r0) {z : V5 ℝ} (hz : In S.den lo hi z) (h0 : lo.x0 < S.den.x0 * z.x0) (hs : 0 < z.x0) :
    (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ sumR p z) ∨ NoPassage x w (sumR μ z / v0) (sumR Q z / (3 * v0)) (3 * sumR a z / r0) (3 * sumR b z / r0) (sumR d z / r0) := by
  have hv' : (v0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hr' : (r0 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  refine (Field.Chart.noPassage_of_testAll rational_is hC (V := turnedVert x w) (between_lists h) hz h0 hs fun m hm => absurd hm (by simp [chart])).imp ?_ fun h hp => h ?_
  · rintro ⟨_, hR', h⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hR'
    exact ⟨R, hR, fun p hp => by simpa [evR_times] using h _ (List.mem_map_of_mem hp)⟩
  · have m0 : mon z ⟨0, 0, 0, 0, 0⟩ = 1 := by simp [mon]
    have hn : (chart v0 r0 μ Q a b d S regs).nR 0 z = (25 * v0 : ℝ) • view (sumR μ z / v0) (sumR Q z / (3 * v0)) := by
      funext i; fin_cases i <;> simp [Field.Chart.nR, chart, evR, evR_times, m0, Elt.val, view] <;> field_simp
    have hq : (chart v0 r0 μ Q a b d S regs).qR 0 z = 25 * r0 * 1 := by simp [Field.Chart.qR, chart, evR, m0, Elt.val]
    have hu : (chart v0 r0 μ Q a b d S regs).uR 0 z = (25 * r0 : ℝ) • rot (3 * sumR a z / r0) (3 * sumR b z / r0) (sumR d z / r0) := by
      funext i; fin_cases i <;> simp [Field.Chart.uR, chart, evR_times, rot] <;> field_simp
    rw [hn, hq, hu]
    exact passage_scale (by positivity) (by positivity) hp

end CompactSnubCube

end
