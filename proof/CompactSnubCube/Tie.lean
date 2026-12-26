module

public import Compact.FieldTree

@[expose] public section

/-!
# The snub cube near its ties: the form of the charts

The vertices are those of Wikipedia's snub cube times `t`, where `t³ = t² + t + 1`: `(±t, ±1, ±t²)` and so on. There is a curve of poses where the two shadows touch, and there is no room
in any direction. It ends at the view `X = (t + 1, t - 1, 0)` with the rotation 1, and consists of the views `X + μ E` with the rotations by the quaternions `1 + μ e_z`, where
`E = (1 - t, t + 1, 0)`. Near the curve all charts use these coordinates:

* the view `X + μ E + 3 Q e_z`, and
* the quaternion `1 + a X / 3 + b E / 3 + d e_z`.

In a chart, `μ`, `Q`, `a` and `b` are monomials in the variables of the chart, and `d` is a sum of monomials. `chart_noPassage` is the statement for all charts.
-/

namespace CompactSnubCube

open Compact Compact.Field Compact.Local
open scoped Matrix

/-- A monomial times an integer. -/
structure Mono where
  c : ℤ
  e : Deg

/-- The monomial times `a₀ + a₁ t`. -/
def Mono.times (m : Mono) (a0 a1 : ℤ) : FTerm := ⟨m.e, (m.c * a0, m.c * a1, 0)⟩

/-- The value. -/
noncomputable def Mono.val (m : Mono) (x : V5 ℝ) : ℝ := m.c * mon x m.e

/-- A sum of monomials. -/
def sum (l : List Mono) : List FTerm := l.map (Mono.times · 1 0)
noncomputable def sumR (l : List Mono) (x : V5 ℝ) : ℝ := (l.map (Mono.val · x)).sum

/-- The vertices, in the order of the integer lists in `Solid.lean`. -/
def points : List Field.Pt :=
  let t : Elt := (0, 1, 0); let t' : Elt := (0, -1, 0); let o : Elt := (1, 0, 0); let o' : Elt := (-1, 0, 0); let s : Elt := (0, 0, 1); let s' : Elt := (0, 0, -1)
  [(t, o, s'), (t, o', s), (t', o, s), (t', o', s'), (t, s, o), (t, s', o'), (t', s, o'), (t', s', o), (o, t, s), (o, t', s'), (o', t, s'), (o', t', s),
   (o, s, t'), (o, s', t), (o', s, t), (o', s', t'), (s, t, o'), (s, t', o), (s', t, o), (s', t', o'), (s, o, t), (s, o', t'), (s', o, t'), (s', o', t)]

/-- The degrees and the sizes of a chart. -/
structure Dims where
  (dn du dr : Deg)
  br : ℕ
  (den B : V5 ℕ)
  E : ℕ

/-- A chart: `v₀ μ`, `3 v₀ Q`, `r₀ a / 3`, `r₀ b / 3` and `r₀ d` are given. -/
def chart (v0 r0 : ℕ) (μ Q a b : Mono) (d : List Mono) (S : Dims) (regs : List (List (List Mono)) := []) : Field.Chart where
  F := tribonacci
  vs := points
  vm := 3
  b0 := ((1, 1, 0), (-1, 1, 0), (0, 0, 0))
  b1 := ((1, -1, 0), (1, 1, 0), (0, 0, 0))
  b2 := ((0, 0, 0), (0, 0, 0), (1, 0, 0))
  n0 := [⟨⟨0, 0, 0, 0, 0⟩, (v0, v0, 0)⟩, μ.times 1 (-1)]
  n1 := [⟨⟨0, 0, 0, 0, 0⟩, (-v0, v0, 0)⟩, μ.times 1 1]
  n2 := sum [Q]
  q := [⟨⟨0, 0, 0, 0, 0⟩, (r0, 0, 0)⟩]
  u0 := [a.times 1 1, b.times 1 (-1)]
  u1 := [a.times (-1) 1, b.times 1 1]
  u2 := sum d
  dn := S.dn
  du := S.du
  dr := S.dr
  regs := regs.map (·.map sum)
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

/-- View and quaternion can be multiplied by numbers. -/
theorem passage_scale {J : Type*} {V : J → Fin 3 → ℝ} {n u : Fin 3 → ℝ} {q c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h : Passage V n q u) : Passage V (c • n) (k * q) (k • u) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨k ^ 2 • τ, fun d hd hd0 i => ?_⟩
  have hd' : d ⬝ᵥ n = 0 := by rw [dotProduct_smul, smul_eq_mul] at hd; exact (mul_eq_zero.mp hd).resolve_left hc
  obtain ⟨j, hj⟩ := hτ d hd' hd0 i
  refine ⟨j, ?_⟩
  have e1 : turn (k * q) (k • u) (V i) = k ^ 2 • turn q u (V i) := by
    funext j
    simp only [turn, smul_dotProduct, dotProduct_smul, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : qsq (k * q) (k • u) = k ^ 2 * qsq q u := by simp only [qsq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  simp only [e1, e2, dotProduct_smul, smul_eq_mul, ← mul_add, mul_assoc]
  exact mul_lt_mul_of_pos_left hj (by positivity)

theorem evR_sum (x : V5 ℝ) : ∀ l : List Mono, evR t x (sum l) = sumR l x
  | [] => rfl
  | m :: l => by
    have := evR_sum x l
    simp only [sum, sumR, List.map_cons, evR, List.sum_cons] at this ⊢
    rw [this]
    simp [Mono.times, Mono.val, Elt.val]; ring

/-- **The charts.** The pose isn't a passage, or it is in a region that is treated elsewhere. -/
theorem chart_noPassage (ht : t ^ 3 = t ^ 2 + t + 1) {v0 r0 : ℕ} {μ Q a b : Mono} {d : List Mono} {S : Dims} {regs : List (List (List Mono))} {lo hi : V5 ℤ}
    (h : (chart v0 r0 μ Q a b d S regs).Ok lo hi) (hv : 0 < v0) (hr : 0 < r0) {x : V5 ℝ} (hx : In S.den lo hi x) (h0 : lo.x0 < S.den.x0 * x.x0) (hs : 0 < x.x0) :
    (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ sumR p x) ∨ NoPassage t (μ.val x / v0) (Q.val x / (3 * v0)) (3 * a.val x / r0) (3 * b.val x / r0) (sumR d x / r0) := by
  have hv' : (v0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hr' : (r0 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  refine (Field.Chart.noPassage_of_test (tribonacci_is ht) h hx h0 hs fun m hm => absurd hm (by simp [chart])).imp ?_ fun h hp => h ?_
  · rintro ⟨_, hR', h⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hR'
    exact ⟨R, hR, fun p hp => by rw [← evR_sum (t := t)]; exact h _ (List.mem_map_of_mem hp)⟩
  · have m0 : mon x ⟨0, 0, 0, 0, 0⟩ = 1 := by simp [mon]
    have hn : (chart v0 r0 μ Q a b d S regs).nR t x = (v0 : ℝ) • view t (μ.val x / v0) (Q.val x / (3 * v0)) := by
      funext i; fin_cases i
      · simp [Field.Chart.nR, chart, evR, m0, Mono.times, Mono.val, Elt.val, view]; field_simp; ring
      · simp [Field.Chart.nR, chart, evR, m0, Mono.times, Mono.val, Elt.val, view]; field_simp; ring
      · simp only [Field.Chart.nR, chart, evR_sum]; simp [sumR, view]; field_simp
    have hq : (chart v0 r0 μ Q a b d S regs).qR t x = r0 * 1 := by simp [Field.Chart.qR, chart, evR, m0, Elt.val]
    have hu : (chart v0 r0 μ Q a b d S regs).uR t x = (r0 : ℝ) • rot t (3 * a.val x / r0) (3 * b.val x / r0) (sumR d x / r0) := by
      funext i; fin_cases i
      · simp [Field.Chart.uR, chart, evR, Mono.times, Mono.val, Elt.val, rot]; field_simp; ring
      · simp [Field.Chart.uR, chart, evR, Mono.times, Mono.val, Elt.val, rot]; field_simp; ring
      · simp only [Field.Chart.uR, chart, evR_sum]; simp [rot]; field_simp
    rw [hn, hq, hu]
    exact passage_scale hv' hr' hp

end CompactSnubCube

end
