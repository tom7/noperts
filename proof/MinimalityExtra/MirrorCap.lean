module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.ArcCap
public import MinimalityExtra.MirrorView
import MinimalityExtra.PassageSymmetry
import MinimalityExtra.RobustNopertsExist

/-!
# The mirror normals of a solid with a three-fold axis

`capSolid x z p₀ p₁ p₂` (see `ArcCap.lean`) has a mirror that exchanges `p₀` and `p₂`. `mirror_cap`: at views close to the normal
`p₀ - p₂` of this mirror, the only fits with a small change of the pose are the trivial one and the mirror image of the trivial one. The
angles at the apex are close to right angles, on either side.

At the normal the outline is the pentagon with the corners `0`, `p₀` (over `p₂`), `x p₀ + z p₁ + x p₂`, `x p₀ + x p₁ + z p₂` (over its mirror
image) and `p₁`. The rows of its five sides give `RigidAlong` (`rigidAlong_cap`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace MirrorCap

open Robust ArcCap MirrorView

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ## The pentagon -/

theorem nonneg_at_zero {F : ℝ → ℝ} (hF : Continuous F) (h : ∀ t, 0 < t → 0 ≤ F t) : 0 ≤ F 0 := by
  have l : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto l (eventually_mem_nhdsWithin.mono fun t ht => h t ht)

/-- The rows at the corner `v i`: `n` is a direction in which only this corner is extreme, and `m` one in which it is extreme. -/
theorem corner {ι : Type*} {v : ι → ℝ³} {a b c d e f : ℝ}
    (K : ∀ m0 m1 : ℝ, ∃ i, (∀ j, m0 * v j 0 + m1 * v j 1 ≤ m0 * v i 0 + m1 * v i 1) ∧
      (v i 2 = 0 → m0 * (e + a * v i 0 + b * v i 1) + m1 * (f + c * v i 0 + d * v i 1) ≤ 0) ∧
      (v i 2 ≠ 0 → 0 ≤ a * m0 ^ 2 + (b + c) * m0 * m1 + d * m1 ^ 2))
    (i : ι) (m0 m1 n0 n1 : ℝ) (hm : ∀ j, m0 * v j 0 + m1 * v j 1 ≤ m0 * v i 0 + m1 * v i 1)
    (hn : ∀ j, (v j 0 = v i 0 ∧ v j 1 = v i 1 ∧ (v i 2 = 0 → v j 2 = 0) ∧ (v i 2 ≠ 0 → v j 2 ≠ 0)) ∨
      n0 * v j 0 + n1 * v j 1 < n0 * v i 0 + n1 * v i 1) :
    (v i 2 = 0 → m0 * (e + a * v i 0 + b * v i 1) + m1 * (f + c * v i 0 + d * v i 1) ≤ 0) ∧
      (v i 2 ≠ 0 → 0 ≤ a * m0 ^ 2 + (b + c) * m0 * m1 + d * m1 ^ 2) := by
  have key : ∀ t : ℝ, 0 < t →
      (v i 2 = 0 → 0 ≤ -((m0 + t * n0) * (e + a * v i 0 + b * v i 1) + (m1 + t * n1) * (f + c * v i 0 + d * v i 1))) ∧
      (v i 2 ≠ 0 → 0 ≤ a * (m0 + t * n0) ^ 2 + (b + c) * (m0 + t * n0) * (m1 + t * n1) + d * (m1 + t * n1) ^ 2) := by
    intro t ht
    obtain ⟨j, h1, h2, h3⟩ := K (m0 + t * n0) (m1 + t * n1)
    rcases hn j with ⟨e0, e1, e2, e3⟩ | h4
    · rw [e0, e1] at h2
      exact ⟨fun h => by linarith [h2 (e2 h)], fun h => h3 (e3 h)⟩
    · exfalso
      have h5 := h1 i
      have h6 := hm j
      have h7 := mul_lt_mul_of_pos_left h4 ht
      linarith
  constructor
  · intro h
    have := nonneg_at_zero (F := fun t => -((m0 + t * n0) * (e + a * v i 0 + b * v i 1)
      + (m1 + t * n1) * (f + c * v i 0 + d * v i 1))) (by fun_prop) fun t ht => (key t ht).1 h
    simp only [zero_mul, add_zero] at this
    linarith
  · intro h
    have := nonneg_at_zero (F := fun t => a * (m0 + t * n0) ^ 2 + (b + c) * (m0 + t * n0) * (m1 + t * n1) + d * (m1 + t * n1) ^ 2)
      (by fun_prop) fun t ht => (key t ht).2 h
    simpa only [zero_mul, add_zero] using this

/-- The solid with the normal of the mirror as third axis. -/
def model (c g h x z : ℝ) : Fin 7 → ℝ³ := capSolid x z !₂[c, g, h] !₂[0, 1, 0] !₂[c, g, -h]

/-- The indices under the mirror. -/
def flip : Fin 7 → Fin 7 := ![0, 3, 2, 1, 6, 5, 4]

theorem mirror_model (c g h x z : ℝ) : Mirror flip (model c g h x z) := by
  intro i
  fin_cases i <;> simp [flip, model, capSolid] <;> constructor <;> ring

theorem model_right (r x z : ℝ) : model r 0 r x z = ![!₂[0, 0, 0], !₂[r, 0, r], !₂[0, 1, 0], !₂[r, 0, -r],
    !₂[(x + z) * r, x, -((x - z) * r)], !₂[2 * x * r, z, 0], !₂[(x + z) * r, x, (x - z) * r]] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [model, capSolid] <;> ring

/-- The nine rows leave only the zero motion. -/
theorem finish {r x z a b c d e f : ℝ} (hr : 0 < r) (hr2 : 2 * r ^ 2 = 1) (hz : 0 < z) (hzx : z < x) (hx1 : x < 1)
    (hxz : 1 < 2 * x + z) (c1 : 0 ≤ e) (c2 : 0 ≤ f) (c3 : 0 ≤ e + b) (c4 : (1 - x) * (e + b) + (x + z) * r * (f + d) ≤ 0)
    (c5 : z * (e + a * (2 * x * r) + b * z) + -((2 * x - 1) * r) * (f + c * (2 * x * r) + d * z) ≤ 0)
    (c6 : 1 * (e + a * (2 * x * r) + b * z) + r * (f + c * (2 * x * r) + d * z) ≤ 0) (c7 : 0 ≤ d)
    (c8 : 0 ≤ a * z ^ 2 + (b + c) * z * -((2 * x - 1) * r) + d * (-((2 * x - 1) * r)) ^ 2)
    (c9 : 0 ≤ a * 1 ^ 2 + (b + c) * 1 * r + d * r ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hx : 0 < x := hz.trans hzx
  have q0 : 0 ≤ (1 - x) * (e + b) := mul_nonneg (by linarith) c3
  have hpos : 0 < (x + z) * r := mul_pos (by linarith) hr
  have q1 : 0 ≤ (x + z) * r * f := mul_nonneg hpos.le c2
  have q2 : 0 ≤ (x + z) * r * d := mul_nonneg hpos.le c7
  have f0 : f = 0 := (mul_eq_zero.1 (by linarith : (x + z) * r * f = 0)).resolve_left hpos.ne'
  have d0 : d = 0 := (mul_eq_zero.1 (by linarith : (x + z) * r * d = 0)).resolve_left hpos.ne'
  have b0 : b = -e := by
    have := (mul_eq_zero.1 (by linarith : (1 - x) * (e + b) = 0)).resolve_left (by linarith)
    linarith
  subst f0 d0 b0
  obtain ⟨s, hs⟩ : ∃ s, s = -e + c := ⟨_, rfl⟩
  obtain rfl : c = s + e := by linarith
  have hxr : 0 < 2 * x * r := by positivity
  have g1 : 0 ≤ a + s * r := by linear_combination c9
  have g2 : 0 ≤ 2 * x * r * (a + s * r) := mul_nonneg hxr.le g1
  have g3 : (1 - z + x) * e + 2 * x * r * (a + s * r) ≤ 0 := by linear_combination c6 - x * e * hr2
  have e0 : e = 0 := by
    have h1 : 0 ≤ (1 - z + x) * e := mul_nonneg (by linarith) c1
    exact (mul_eq_zero.1 (by linarith : (1 - z + x) * e = 0)).resolve_left (by linarith)
  subst e0
  have a0 : a = -(s * r) := by
    have := (mul_eq_zero.1 (by linarith : 2 * x * r * (a + s * r) = 0)).resolve_left hxr.ne'
    linarith
  subst a0
  have s1 : 0 ≤ x * (2 * x + z - 1) * s := by linear_combination c5 + x * (2 * x + z - 1) * s * hr2
  have s2 : 0 ≤ z * r * (2 * x + z - 1) * (-s) := by linear_combination c8
  have s0 : s = 0 := by
    have h1 : 0 < x * (2 * x + z - 1) := mul_pos hx (by linarith)
    have h2 : 0 < z * r * (2 * x + z - 1) := mul_pos (by positivity) (by linarith)
    have h3 := nonneg_of_mul_nonneg_right s1 h1
    have h4 := nonneg_of_mul_nonneg_right s2 h2
    linarith
  subst s0
  simp

/-- The pentagon: a linear form is at most `B` on the shadow if it is so at the five corners. -/
theorem pent_le {r x z m0 m1 B : ℝ} (h0 : 0 ≤ B) (h1 : m0 * r ≤ B) (h2 : m1 ≤ B) (h5 : m0 * (2 * x * r) + m1 * z ≤ B)
    (h6 : m0 * ((x + z) * r) + m1 * x ≤ B) (j : Fin 7) : m0 * model r 0 r x z j 0 + m1 * model r 0 r x z j 1 ≤ B := by
  rw [model_right]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero, zero_add] <;> assumption

/-- The values of `model` at the corners. -/
theorem model_values (r x z : ℝ) :
    (model r 0 r x z 0 0 = 0 ∧ model r 0 r x z 0 1 = 0 ∧ model r 0 r x z 0 2 = 0) ∧
    (model r 0 r x z 1 0 = r ∧ model r 0 r x z 1 1 = 0 ∧ model r 0 r x z 1 2 = r) ∧
    (model r 0 r x z 2 0 = 0 ∧ model r 0 r x z 2 1 = 1 ∧ model r 0 r x z 2 2 = 0) ∧
    (model r 0 r x z 3 0 = r ∧ model r 0 r x z 3 1 = 0 ∧ model r 0 r x z 3 2 = -r) ∧
    (model r 0 r x z 4 0 = (x + z) * r ∧ model r 0 r x z 4 1 = x ∧ model r 0 r x z 4 2 = -((x - z) * r)) ∧
    (model r 0 r x z 5 0 = 2 * x * r ∧ model r 0 r x z 5 1 = z ∧ model r 0 r x z 5 2 = 0) ∧
    (model r 0 r x z 6 0 = (x + z) * r ∧ model r 0 r x z 6 1 = x ∧ model r 0 r x z 6 2 = (x - z) * r) := by
  rw [model_right]
  simp

theorem rigidAlong_cap {r x z : ℝ} (hr : 0 < r) (hr2 : 2 * r ^ 2 = 1) (hz : 0 < z) (hzx : z < x) (hx1 : x < 1)
    (hxz : 1 < 2 * x + z) : RigidAlong (model r 0 r x z) := by
  intro a b c d e f K
  have hx : 0 < x := hz.trans hzx
  have p1 : 0 < r * z := mul_pos hr hz
  have p2 : 0 < r * x := mul_pos hr hx
  have p3 : 0 < r * ((x - z) * (2 * x + z - 1)) := mul_pos hr (mul_pos (by linarith) (by linarith))
  have p4 : 0 < r * (2 * x + z - 1) := mul_pos hr (by linarith)
  have p5 : 0 < r * z * (1 - z) := mul_pos p1 (by linarith)
  have p6 : 0 < r * x * (1 - z) := mul_pos p2 (by linarith)
  have p7 : 0 < r * x * x := mul_pos p2 hx
  have r0 : r ≠ 0 := hr.ne'
  have s0 : (x - z) * r ≠ 0 := mul_ne_zero (by linarith) r0
  have C := corner K
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩, ⟨g0, g1, g2⟩⟩ := model_values r x z
  -- directions in which one corner is extreme
  have n0 : ∀ j, (model r 0 r x z j 0 = model r 0 r x z 0 0 ∧ model r 0 r x z j 1 = model r 0 r x z 0 1 ∧
      (model r 0 r x z 0 2 = 0 → model r 0 r x z j 2 = 0) ∧ (model r 0 r x z 0 2 ≠ 0 → model r 0 r x z j 2 ≠ 0)) ∨
      (-1) * model r 0 r x z j 0 + (-1) * model r 0 r x z j 1 < (-1) * model r 0 r x z 0 0 + (-1) * model r 0 r x z 0 1 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact Or.inl (by simp)
    all_goals right; simp only [a0, a1, b0, b1, c0, c1, d0, d1, e0, e1, f0, f1, g0, g1]; linarith
  have n2 : ∀ j, (model r 0 r x z j 0 = model r 0 r x z 2 0 ∧ model r 0 r x z j 1 = model r 0 r x z 2 1 ∧
      (model r 0 r x z 2 2 = 0 → model r 0 r x z j 2 = 0) ∧ (model r 0 r x z 2 2 ≠ 0 → model r 0 r x z j 2 ≠ 0)) ∨
      (-x) * model r 0 r x z j 0 + ((x + z) * r) * model r 0 r x z j 1
        < (-x) * model r 0 r x z 2 0 + ((x + z) * r) * model r 0 r x z 2 1 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    pick_goal 3
    · exact Or.inl (by simp)
    all_goals right; simp only [a0, a1, b0, b1, c0, c1, d0, d1, e0, e1, f0, f1, g0, g1]; linarith
  have n5 : ∀ j, (model r 0 r x z j 0 = model r 0 r x z 5 0 ∧ model r 0 r x z j 1 = model r 0 r x z 5 1 ∧
      (model r 0 r x z 5 2 = 0 → model r 0 r x z j 2 = 0) ∧ (model r 0 r x z 5 2 ≠ 0 → model r 0 r x z j 2 ≠ 0)) ∨
      (z + 1) * model r 0 r x z j 0 + (r - (2 * x - 1) * r) * model r 0 r x z j 1
        < (z + 1) * model r 0 r x z 5 0 + (r - (2 * x - 1) * r) * model r 0 r x z 5 1 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    pick_goal 6
    · exact Or.inl (by simp)
    all_goals right; simp only [a0, a1, b0, b1, c0, c1, d0, d1, e0, e1, f0, f1, g0, g1]; linarith
  have n1 : ∀ j, (model r 0 r x z j 0 = model r 0 r x z 1 0 ∧ model r 0 r x z j 1 = model r 0 r x z 1 1 ∧
      (model r 0 r x z 1 2 = 0 → model r 0 r x z j 2 = 0) ∧ (model r 0 r x z 1 2 ≠ 0 → model r 0 r x z j 2 ≠ 0)) ∨
      z * model r 0 r x z j 0 + (-1 - (2 * x - 1) * r) * model r 0 r x z j 1
        < z * model r 0 r x z 1 0 + (-1 - (2 * x - 1) * r) * model r 0 r x z 1 1 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    pick_goal 2
    · exact Or.inl (by simp)
    pick_goal 3
    · exact Or.inl ⟨by rw [d0, b0], by rw [d1, b1], fun h => absurd (b2 ▸ h) r0, fun _ => by rw [d2]; exact neg_ne_zero.2 r0⟩
    all_goals right; simp only [a0, a1, b0, b1, c0, c1, e0, e1, f0, f1, g0, g1]; linarith
  have n6 : ∀ j, (model r 0 r x z j 0 = model r 0 r x z 6 0 ∧ model r 0 r x z j 1 = model r 0 r x z 6 1 ∧
      (model r 0 r x z 6 2 = 0 → model r 0 r x z j 2 = 0) ∧ (model r 0 r x z 6 2 ≠ 0 → model r 0 r x z j 2 ≠ 0)) ∨
      (2 - x) * model r 0 r x z j 0 + (r + (x + z) * r) * model r 0 r x z j 1
        < (2 - x) * model r 0 r x z 6 0 + (r + (x + z) * r) * model r 0 r x z 6 1 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    pick_goal 7
    · exact Or.inl (by simp)
    pick_goal 5
    · exact Or.inl ⟨by rw [e0, g0], by rw [e1, g1], fun h => absurd (g2 ▸ h) s0, fun _ => by rw [e2]; exact neg_ne_zero.2 s0⟩
    all_goals right; simp only [a0, a1, b0, b1, c0, c1, d0, d1, f0, f1, g0, g1]; linarith
  -- the rows
  have c1' := (C 0 (-1) 0 _ _ (by rw [a0, a1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n0).1 a2
  have c2' := (C 0 0 (-1) _ _ (by rw [a0, a1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n0).1 a2
  have c3 := (C 2 (-1) 0 _ _ (by rw [c0, c1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n2).1 c2
  have c4 := (C 2 (1 - x) ((x + z) * r) _ _
    (by rw [c0, c1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n2).1 c2
  have c5 := (C 5 z (-((2 * x - 1) * r)) _ _
    (by rw [f0, f1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n5).1 f2
  have c6 := (C 5 1 r _ _ (by rw [f0, f1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n5).1 f2
  have c7 := (C 1 0 (-1) _ _ (by rw [b0, b1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n1).2
    (by rw [b2]; exact r0)
  have c8 := (C 1 z (-((2 * x - 1) * r)) _ _
    (by rw [b0, b1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n1).2 (by rw [b2]; exact r0)
  have c9 := (C 6 1 r _ _ (by rw [g0, g1]; exact pent_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) n6).2
    (by rw [g2]; exact s0)
  rw [a0, a1] at c1' c2'
  rw [c0, c1] at c3 c4
  rw [f0, f1] at c5 c6
  clear n0 n1 n2 n5 n6 C K a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 e0 e1 e2 f0 f1 f2 g0 g1 g2 s0
  exact finish hr hr2 hz hzx hx1 hxz (by linarith) (by linarith) (by linarith) (by linarith) c5 c6 (by linarith) c8 c9

/-! ## The frame of the mirror -/

theorem fits_of_hull {ι : Type*} {w : ι → ℝ³} {M M' : M₃} {o : ℝ²}
    (h : ∀ i, o + sh M' (w i) ∈ convexHull ℝ (Set.range fun j => sh M (w j))) : Fits w M' o M := by
  intro m0 m1 i
  by_contra hcon
  push Not at hcon
  have h1 : convexHull ℝ (Set.range fun j => sh M (w j)) ⊆
      {y : ℝ² | m0 * y 0 + m1 * y 1 < m0 * (o 0 + sh M' (w i) 0) + m1 * (o 1 + sh M' (w i) 1)} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (f := fun y : ℝ² => m0 * y 0 + m1 * y 1)
      ⟨fun y w => by simp; ring, fun a y => by simp; ring⟩ _)
    rintro _ ⟨j, rfl⟩
    exact hcon j
  simpa using h1 (h i)

/-- Two rotations with the same shadows are equal. -/
theorem eq_of_forall_sh {R R' : M₃} (hR : R ∈ SO3) (hR' : R' ∈ SO3) (h : ∀ x, sh R x = sh R' x) : R = R' := by
  have r : ∀ (i : Fin 2) (j : Fin 3), R i.castSucc j = R' i.castSucc j := by
    intro i j
    have := congrFun (congrArg WithLp.ofLp (h (EuclideanSpace.single j 1))) i
    simp only [sh_eq] at this
    fin_cases i <;> fin_cases j <;> simpa using this
  have r0 : ∀ j, R 0 j = R' 0 j := r 0
  have r1 : ∀ j, R 1 j = R' 1 j := r 1
  obtain ⟨u0, u1, u2⟩ := RobustExist.row_two hR
  obtain ⟨w0, w1, w2⟩ := RobustExist.row_two hR'
  simp only [r0, r1] at u0 u1 u2
  ext i j
  fin_cases i
  · exact r0 j
  · exact r1 j
  · fin_cases j
    · exact u0.trans w0.symm
    · exact u1.trans w1.symm
    · exact u2.trans w2.symm

theorem sh_mul (R F : M₃) (x : ℝ³) : sh (R * F) x = sh R (F.toEuclideanLin x) := by
  rw [sh, sh, MinimalityExtra.tel_mul]

/-- The coordinates of the solid in the frame of the mirror. -/
theorem exists_frame {g c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hc2 : c ^ 2 = (1 + g) / 2 - g ^ 2) (hh2 : h ^ 2 = (1 - g) / 2)
    {p₀ p₁ p₂ : ℝ³} (E : Edges g p₀ p₁ p₂) : ∃ F : M₃, F * Fᵀ = 1 ∧ F.toEuclideanLin !₂[c, g, h] = p₀ ∧
      F.toEuclideanLin !₂[0, 1, 0] = p₁ ∧ F.toEuclideanLin !₂[c, g, -h] = p₂ ∧
      F.toEuclideanLin !₂[0, 0, 1] = (2 * h)⁻¹ • (p₀ - p₂) := by
  obtain ⟨e0, e1, e2, e01, e02, e12⟩ := E
  rw [inner3] at e0 e1 e2 e01 e02 e12
  obtain ⟨u, hu⟩ : ∃ u, u * c = 1 := ⟨c⁻¹, inv_mul_cancel₀ hc.ne'⟩
  obtain ⟨k, hk, hk'⟩ : ∃ k, k * (2 * h) = 1 ∧ (2 * h)⁻¹ = k := ⟨_, inv_mul_cancel₀ (by positivity), rfl⟩
  let F : M₃ := !![u * ((p₀ 0 + p₂ 0) / 2 - g * p₁ 0), p₁ 0, k * (p₀ 0 - p₂ 0);
    u * ((p₀ 1 + p₂ 1) / 2 - g * p₁ 1), p₁ 1, k * (p₀ 1 - p₂ 1);
    u * ((p₀ 2 + p₂ 2) / 2 - g * p₁ 2), p₁ 2, k * (p₀ 2 - p₂ 2)]
  have hF : ∀ x : ℝ³, ∀ i, F.toEuclideanLin x i = u * ((p₀ i + p₂ i) / 2 - g * p₁ i) * x 0 + p₁ i * x 1
      + k * (p₀ i - p₂ i) * x 2 := by
    intro x i
    rw [tel_apply]; fin_cases i <;> simp [F]
  have h1 : Fᵀ * F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination u ^ 2 * (e0 / 4 + e2 / 4 + e02 / 2 - g * e01 - g * e12 + g ^ 2 * e1) - u ^ 2 * hc2 + (u * c + 1) * hu
    · linear_combination u * (e01 / 2 + e12 / 2 - g * e1)
    · linear_combination u * k * (e0 / 2 - e2 / 2 - g * e01 + g * e12)
    · linear_combination u * (e01 / 2 + e12 / 2 - g * e1)
    · linear_combination e1
    · linear_combination k * (e01 - e12)
    · linear_combination u * k * (e0 / 2 - e2 / 2 - g * e01 + g * e12)
    · linear_combination k * (e01 - e12)
    · linear_combination k ^ 2 * (e0 + e2 - 2 * e02) - 4 * k ^ 2 * hh2 + (k * (2 * h) + 1) * hk
  refine ⟨F, mul_eq_one_comm.mp h1, ?_, ?_, ?_, ?_⟩ <;> ext i <;> rw [hF] <;> simp [hk']
  · linear_combination ((p₀ i + p₂ i) / 2 - g * p₁ i) * hu + (p₀ i - p₂ i) / 2 * hk
  · linear_combination ((p₀ i + p₂ i) / 2 - g * p₁ i) * hu - (p₀ i - p₂ i) / 2 * hk

theorem map_capSolid (F : M₃) (x z : ℝ) (p₀ p₁ p₂ : ℝ³) (i : Fin 7) : F.toEuclideanLin (capSolid x z p₀ p₁ p₂ i) =
    capSolid x z (F.toEuclideanLin p₀) (F.toEuclideanLin p₁) (F.toEuclideanLin p₂) i := by
  fin_cases i <;> simp [capSolid]

theorem abs_entry_le {F : M₃} (h : F * Fᵀ = 1) (i j : Fin 3) : |F i j| ≤ 1 := by
  have h1 := congrFun (congrFun h i) i
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h1
  refine abs_le_of_sq_le_sq (b := 1) ?_ (by norm_num)
  have := mul_self_nonneg (F i 0)
  have := mul_self_nonneg (F i 1)
  have := mul_self_nonneg (F i 2)
  fin_cases j
  · change F i 0 ^ 2 ≤ 1 ^ 2; linarith
  · change F i 1 ^ 2 ≤ 1 ^ 2; linarith
  · change F i 2 ^ 2 ≤ 1 ^ 2; linarith

theorem mul_transpose_mul {R F : M₃} (hR : R * Rᵀ = 1) (hF : F * Fᵀ = 1) : (R * F) * (R * F)ᵀ = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul, hR]

theorem continuous_vec {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun q => (!₂[a q, b q, c q] : ℝ³) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  exacts [ha, hb, hc]

theorem continuous_capSolid {X : Type*} [TopologicalSpace X] {x z : X → ℝ} {p₀ p₁ p₂ : X → ℝ³} (hx : Continuous x) (hz : Continuous z)
    (h0 : Continuous p₀) (h1 : Continuous p₁) (h2 : Continuous p₂) (i : Fin 7) :
    Continuous fun q => capSolid (x q) (z q) (p₀ q) (p₁ q) (p₂ q) i := by
  fin_cases i
  exacts [continuous_const, h0, h1, h2, ((hz.smul h0).add (hx.smul h1)).add (hx.smul h2),
    ((hx.smul h0).add (hz.smul h1)).add (hx.smul h2), ((hx.smul h0).add (hx.smul h1)).add (hz.smul h2)]

/-- The solids in the frame of the mirror depend continuously on the parameters. -/
theorem exists_near (x₀ z₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ x z g : ℝ, |x - x₀| < δ → |z - z₀| < δ → |g| < δ →
    ∀ i, ‖model √((1 + g) / 2 - g ^ 2) g √((1 - g) / 2) x z i - model √(1 / 2) 0 √(1 / 2) x₀ z₀ i‖ < η := by
  have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (x₀, z₀, 0), ∀ i, ‖model √((1 + q.2.2) / 2 - q.2.2 ^ 2) q.2.2 √((1 - q.2.2) / 2) q.1 q.2.1 i
      - model √(1 / 2) 0 √(1 / 2) x₀ z₀ i‖ < η := by
    rw [eventually_all]
    intro i
    have h1 : Continuous fun q : ℝ × ℝ × ℝ =>
        model √((1 + q.2.2) / 2 - q.2.2 ^ 2) q.2.2 √((1 - q.2.2) / 2) q.1 q.2.1 i :=
      continuous_capSolid (by fun_prop) (by fun_prop) (continuous_vec (by fun_prop) (by fun_prop) (by fun_prop))
        (continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)) (continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)) i
    have h2 := (h1.tendsto (x₀, z₀, 0)).eventually (Metric.ball_mem_nhds _ hη)
    have h3 : (1 + (0 : ℝ)) / 2 - 0 ^ 2 = 1 / 2 := by norm_num
    have h4 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    simp only [h3, h4] at h2
    exact h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun x z g ex ez eg i => hball (y := (x, z, g)) ?_ i⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt ex (max_lt ez eg)

/-- **The mirror cap.** Take a solid `capSolid x₀ z₀` with a right angle at the apex, `0 < z₀ < x₀ < 1` and `1 < 2 x₀ + z₀`. Then there is a
`δ > 0` with the following property. Let `x`, `z` be within `δ` of `x₀`, `z₀`, and let the angles at the apex be close to right
angles, on either side. If a shadow of `capSolid x z` fits into its shadow at a view close to the mirror normal `p₀ - p₂`, even with contact, and
the two rotations differ by less than `δ` in each entry, then the offset is zero, and the fit is trivial or it is the mirror image of the
trivial one. -/
theorem mirror_cap {x₀ z₀ : ℝ} (hz : 0 < z₀) (hzx : z₀ < x₀) (hx1 : x₀ < 1) (hxz : 1 < 2 * x₀ + z₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g : ℝ, |x - x₀| < δ → |z - z₀| < δ → |g| < δ → ∀ p₀ p₁ p₂ : ℝ³, Edges g p₀ p₁ p₂ →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, (∀ i, |sh Ro (p₀ - p₂) i| < δ) → (∀ i j, |(Ri - Ro) i j| < δ) →
      ∀ o, (∀ i, o + sh Ri (capSolid x z p₀ p₁ p₂ i) ∈
        convexHull ℝ (Set.range fun j => sh Ro (capSolid x z p₀ p₁ p₂ j))) →
      o = 0 ∧ (Ri = Ro ∨ (sh Ri p₀ = sh Ro p₂ ∧ sh Ri p₁ = sh Ro p₁ ∧ sh Ri p₂ = sh Ro p₀)) := by
  have r0 : 0 < √(1 / 2 : ℝ) := by positivity
  have r2 : 2 * √(1 / 2 : ℝ) ^ 2 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨η, hη, key⟩ := MirrorView.exists_radius (v := model √(1 / 2) 0 √(1 / 2) x₀ z₀) (σ := flip) (by
    intro i
    have h1 : ¬ (x₀ - z₀ = 0) := by intro h; linarith
    rw [model_right]
    fin_cases i <;> simp [flip, h1]) (rigidAlong_cap r0 r2 hz hzx hx1 hxz)
  obtain ⟨δ, hδ, hball⟩ := exists_near x₀ z₀ hη
  refine ⟨min (min δ (η / 4)) (1 / 4), by positivity, ?_⟩
  intro x z g ex ez eg p₀ p₁ p₂ E Ri hRi Ro hRo hU hd o hfit
  simp only [lt_min_iff] at ex ez eg hU hd
  have eg' := abs_lt.1 eg.2
  have g2 : g ^ 2 ≤ 1 / 16 := by nlinarith
  have hnear := hball x z g ex.1.1 ez.1.1 eg.1.1
  have hc : 0 < √((1 + g) / 2 - g ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hh : 0 < √((1 - g) / 2) := Real.sqrt_pos.2 (by linarith)
  have hc2 := Real.sq_sqrt (by linarith : 0 ≤ (1 + g) / 2 - g ^ 2)
  have hh2 := Real.sq_sqrt (by linarith : 0 ≤ (1 - g) / 2)
  generalize √((1 + g) / 2 - g ^ 2) = c at hnear hc hc2
  generalize √((1 - g) / 2) = h at hnear hh hh2
  have hh1 : 1 ≤ 2 * h := by nlinarith
  obtain ⟨F, hF, F0, F1, F2, F3⟩ := exists_frame hc hh hc2 hh2 E
  have hw : ∀ i, F.toEuclideanLin (model c g h x z i) = capSolid x z p₀ p₁ p₂ i := by
    intro i; rw [model, map_capSolid, F0, F1, F2]
  have hview : ∀ i : Fin 2, (Ro * F) i.castSucc 2 = (2 * h)⁻¹ * sh Ro (p₀ - p₂) i := by
    intro i
    have h1 : sh (Ro * F) !₂[0, 0, 1] i = (2 * h)⁻¹ * sh Ro (p₀ - p₂) i := by
      rw [sh_mul, F3, sh_smul_right]; simp
    rw [← h1, sh_eq]
    fin_cases i <;> simp
  have hview' : ∀ i : Fin 2, |(Ro * F) i.castSucc 2| < η := by
    intro i
    rw [hview, abs_mul, abs_of_pos (by positivity : 0 < (2 * h)⁻¹)]
    have h1 : (2 * h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh1
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (sh Ro (p₀ - p₂) i))
    linarith [(hU i).1.2]
  have mR : ∀ {R : M₃}, R ∈ SO3 → R * Rᵀ = 1 := fun hR => mul_eq_one_comm.mp (transpose_mul_self_of_mem hR)
  obtain ⟨ho, hr⟩ := key (model c g h x z) hnear (mirror_model _ _ _ _ _) (Ro * F) (Ri * F)
    (mul_transpose_mul (mR hRo) hF) (mul_transpose_mul (mR hRi) hF) (hview' 0) (hview' 1) (by
      intro i j
      rw [← Matrix.sub_mul, Matrix.mul_apply, Fin.sum_univ_three]
      refine (abs_add_three _ _ _).trans_lt ?_
      have h1 : ∀ k, |(Ri - Ro) i k * F k j| ≤ η / 4 := by
        intro k
        rw [abs_mul]
        have := mul_le_mul (hd i k).1.2.le (abs_entry_le hF k j) (abs_nonneg _) (by positivity)
        linarith
      linarith [h1 0, h1 1, h1 2]) o (by
      refine fits_of_hull fun i => ?_
      simp only [sh_mul, hw]
      exact hfit i)
  refine ⟨ho, ?_⟩
  have hFF : Fᵀ * F = 1 := mul_eq_one_comm.mp hF
  rcases hr with hr | hr
  · refine Or.inl (eq_of_forall_sh hRi hRo fun y => ?_)
    have h1 := hr (Fᵀ.toEuclideanLin y)
    rw [sh_mul, sh_mul, ← MinimalityExtra.tel_mul, hF] at h1
    simpa using h1
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · have := hr !₂[c, g, h] !₂[c, g, -h] rfl rfl rfl
      rwa [sh_mul, sh_mul, F0, F2] at this
    · have := hr !₂[0, 1, 0] !₂[0, 1, 0] rfl rfl (by simp)
      rwa [sh_mul, sh_mul, F1] at this
    · have := hr !₂[c, g, -h] !₂[c, g, h] rfl rfl (by simp)
      rwa [sh_mul, sh_mul, F0, F2] at this

end MirrorCap
