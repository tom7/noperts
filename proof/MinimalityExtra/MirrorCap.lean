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
angles at the apex are right angles or a little obtuse; for solids nearby they may be on either side.

At the normal the outline is the pentagon with the corners `0`, `p₀` (over `p₂`), `x p₀ + z p₁ + x p₂`, `x p₀ + x p₁ + z p₂` (over its mirror
image) and `p₁`. In the frame of `(p₀ + p₂) / 2` and `p₁` it does not depend on the angle at the apex. The rows of its five sides give `RigidAlong`
(`rigidAlong_cap`).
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

/-- The shadow of `capSolid x z` along `p₀ - p₂` in the oblique frame `(p₀ + p₂) / 2`, `p₁`: the first coordinate. It does not depend on the angle
at the apex. -/
def outX (x z : ℝ) : Fin 7 → ℝ := ![0, 1, 0, 1, x + z, 2 * x, x + z]

/-- The second coordinate. -/
def outY (x z : ℝ) : Fin 7 → ℝ := ![0, 0, 1, 0, x, z, x]

/-- The height over the plane of the mirror, divided by the height of `p₀`. -/
def height (x z : ℝ) : Fin 7 → ℝ := ![0, 1, 0, -1, z - x, 0, x - z]

theorem model_eq (c g h x z : ℝ) (i : Fin 7) : model c g h x z i 0 = c * outX x z i ∧ model c g h x z i 1 = g * outX x z i + outY x z i ∧
    model c g h x z i 2 = h * height x z i := by
  fin_cases i <;> simp only [model, capSolid, outX, outY, height, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem flip_eq (x z : ℝ) (i : Fin 7) : outX x z (flip i) = outX x z i ∧ outY x z (flip i) = outY x z i ∧ height x z (flip i) = -height x z i := by
  fin_cases i <;> simp [outX, outY, height, flip]

/-- **The rows leave only the zero motion.** The motion is written in the oblique frame, and `g` is the product of two unit edges at the apex. At a
right angle (`g = 0`) the rows `c7`, `c4` give `d = f = 0` at once. At an obtuse angle `c7` gives `0 ≤ c`, then `c8` gives `0 ≤ a`, and `c6` is a sum
of terms that are not negative. -/
theorem finish {x z g k a b c d e f : ℝ} (hk : 0 < k) (hz : 0 < z) (hzx : z < x) (hx1 : x < 1) (hxz : 1 < 2 * x + z)
    (hg : g = 0 ∨ g < 0 ∧ 1 ≤ 2 * x ∧ 0 ≤ g * z + k * (2 * x - 1) ∧ 0 < z + g * (2 * x - 1))
    (c1 : 0 ≤ e) (c2 : 0 ≤ f) (c3 : 0 ≤ e + b) (c4 : (1 - x) * (e + b) + (x + z) * (f + d) ≤ 0)
    (c5 : z * (e + 2 * x * a + z * b) - (2 * x - 1) * (f + 2 * x * c + z * d) ≤ 0)
    (c6 : (e + 2 * x * a + z * b) + (f + 2 * x * c + z * d) ≤ 0) (c7 : 0 ≤ k * d - g * c)
    (c8 : 0 ≤ (z + g * (2 * x - 1)) * (z * a - (2 * x - 1) * c) - (g * z + k * (2 * x - 1)) * (z * b - (2 * x - 1) * d))
    (c9 : 0 ≤ a + c + (b + d) / 2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hx : 0 < x := hz.trans hzx
  have h1 : 0 ≤ (1 - x) * (e + b) := mul_nonneg (by linarith) c3
  have h2 : f + d ≤ 0 := by
    by_contra! h
    linarith [mul_pos (by linarith only [hz, hzx] : 0 < x + z) h]
  have h3 : 0 ≤ b + d := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (by linarith only [hzx] : 0 < x - z) h, mul_nonneg hx.le c9]
  rcases hg with rfl | ⟨hg, hs, hW, hV⟩
  · have d0 : d = 0 := by
      have h4 : 0 ≤ d := by
        by_contra! h
        linarith [mul_neg_of_pos_of_neg hk h]
      linarith
    subst d0
    obtain rfl : f = 0 := by linarith only [c2, h2]
    have hb : e + b = 0 := (mul_eq_zero.1 (by linarith : (1 - x) * (e + b) = 0)).resolve_left (by linarith)
    obtain rfl : e = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    have ha : a = -c := by
      have h4 : 0 ≤ x * (a + c) := mul_nonneg hx.le (by linarith)
      have := (mul_eq_zero.1 (by linarith : x * (a + c) = 0)).resolve_left hx.ne'
      linarith
    subst ha
    have p1 : 0 < x * (2 * x + z - 1) := mul_pos hx (by linarith)
    have p2 : 0 < z * (2 * x + z - 1) := mul_pos hz (by linarith)
    have q1 : 0 ≤ c := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ x * (2 * x + z - 1) * c) p1
    have q2 : 0 ≤ -c := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ z * (2 * x + z - 1) * -c) p2
    obtain rfl : c = 0 := by linarith
    simp
  · have hd : 0 ≤ -d := by linarith
    have hc : 0 ≤ c := by
      by_contra! h
      linarith [mul_pos_of_neg_of_neg hg h, mul_nonneg hk.le hd]
    have hb : 0 ≤ b := by linarith
    have ha : 0 ≤ a := by
      have q1 : 0 ≤ (g * z + k * (2 * x - 1)) * (z * b - (2 * x - 1) * d) :=
        mul_nonneg hW (by linarith [mul_nonneg hz.le hb, mul_nonneg (by linarith only [hs] : 0 ≤ 2 * x - 1) hd])
      have q2 : 0 ≤ z * a - (2 * x - 1) * c := nonneg_of_mul_nonneg_right (by linarith) hV
      exact nonneg_of_mul_nonneg_right (by linarith [mul_nonneg (by linarith only [hs] : 0 ≤ 2 * x - 1) hc] : 0 ≤ z * a) hz
    have r1 := mul_nonneg hx.le ha
    have r2 := mul_nonneg hx.le hc
    have r3 := mul_nonneg hz.le h3
    obtain rfl : a = 0 := (mul_eq_zero.1 (by linarith : x * a = 0)).resolve_left hx.ne'
    obtain rfl : c = 0 := (mul_eq_zero.1 (by linarith : x * c = 0)).resolve_left hx.ne'
    have hbd : b + d = 0 := (mul_eq_zero.1 (by linarith only [c1, c2, r3, c6] : z * (b + d) = 0)).resolve_left hz.ne'
    have d0 : 0 ≤ d := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ k * d) hk
    exact ⟨rfl, by linarith only [c2, h2, h3, hbd, d0], rfl, by linarith, by linarith, by linarith⟩

/-- **The rows at a corner in the oblique frame.** `μ` is a direction in which the corner `i` is extreme, and `ν` one in which only this corner (with its
mirror image) is extreme. The motion has the matrix `(α, β; γ, δ)` and the offset `(ε, φ)` in the oblique frame. -/
theorem corner_oblique {c g h k x z a b d ε φ γ' : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : k = c ^ 2 + g ^ 2)
    (K : ∀ m0 m1 : ℝ, ∃ i, (∀ j, m0 * model c g h x z j 0 + m1 * model c g h x z j 1 ≤ m0 * model c g h x z i 0 + m1 * model c g h x z i 1) ∧
      (model c g h x z i 2 = 0 → m0 * (c * ε + a * model c g h x z i 0 + c * b * model c g h x z i 1)
        + m1 * (φ + g * ε + γ' * model c g h x z i 0 + d * model c g h x z i 1) ≤ 0) ∧
      (model c g h x z i 2 ≠ 0 → 0 ≤ a * m0 ^ 2 + (c * b + γ') * m0 * m1 + d * m1 ^ 2))
    (i : Fin 7) (μ0 μ1 ν0 ν1 : ℝ) (hm : ∀ j, μ0 * outX x z j + μ1 * outY x z j ≤ μ0 * outX x z i + μ1 * outY x z i)
    (hn : ∀ j, j = i ∨ j = flip i ∨ ν0 * outX x z j + ν1 * outY x z j < ν0 * outX x z i + ν1 * outY x z i) :
    (height x z i = 0 → μ0 * (ε + (a + g * b) * outX x z i + b * outY x z i) +
      μ1 * (φ + (c * γ' + g * d - g * (a + g * b)) * outX x z i + (d - g * b) * outY x z i) ≤ 0) ∧
    (height x z i ≠ 0 → 0 ≤ μ0 * ((a + g * b) * (μ0 - g * μ1) + b * (k * μ1 - g * μ0)) +
      μ1 * ((c * γ' + g * d - g * (a + g * b)) * (μ0 - g * μ1) + (d - g * b) * (k * μ1 - g * μ0))) := by
  obtain ⟨m0, rfl⟩ : ∃ m0, μ0 = c * m0 + g * μ1 := ⟨(μ0 - g * μ1) / c, by field_simp; ring⟩
  obtain ⟨n0, rfl⟩ : ∃ n0, ν0 = c * n0 + g * ν1 := ⟨(ν0 - g * ν1) / c, by field_simp; ring⟩
  subst hk
  have C := corner K i m0 μ1 n0 ν1 (fun j => by
    rw [(model_eq c g h x z j).1, (model_eq c g h x z j).2.1, (model_eq c g h x z i).1, (model_eq c g h x z i).2.1]
    linarith [hm j]) (fun j => by
    rw [(model_eq c g h x z j).1, (model_eq c g h x z j).2.1, (model_eq c g h x z i).1, (model_eq c g h x z i).2.1,
      (model_eq c g h x z j).2.2, (model_eq c g h x z i).2.2]
    rcases hn j with rfl | rfl | h1
    · exact Or.inl ⟨rfl, rfl, fun h => h, fun h => h⟩
    · obtain ⟨e0, e1, e2⟩ := flip_eq x z i
      rw [e0, e1, e2]
      exact Or.inl ⟨rfl, rfl, fun h => by rw [mul_neg, h, neg_zero], fun h => by rw [mul_neg]; exact neg_ne_zero.2 h⟩
    · exact Or.inr (by linarith))
  rw [(model_eq c g h x z i).1, (model_eq c g h x z i).2.1, (model_eq c g h x z i).2.2] at C
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h1 := C.1 (by rw [h0, mul_zero])
    linarith
  · have h1 := mul_nonneg (sq_nonneg c) (C.2 (mul_ne_zero hh.ne' h0))
    linarith

/-- **The solid is rigid at the normal of the mirror**, at a right angle (`g = 0`) and at an obtuse one. For `g < 0` the two last conditions say that
the direction normal to the side from `p₀` to `x p₀ + z p₁ + x p₂` lies between the edges `p₀ + p₂` and `-p₁`, up to scale. -/
theorem rigidAlong_cap {c g h x z : ℝ} (hc : 0 < c) (hh : 0 < h) (hc2 : c ^ 2 = (1 + g) / 2 - g ^ 2) (hg1 : g < 1) (hz : 0 < z) (hzx : z < x)
    (hx1 : x < 1) (hxz : 1 < 2 * x + z)
    (hg : g = 0 ∨ g < 0 ∧ 1 ≤ 2 * x ∧ 0 ≤ g * z + (1 + g) / 2 * (2 * x - 1) ∧ 0 < z + g * (2 * x - 1)) : RigidAlong (model c g h x z) := by
  intro a b' γ' d e' f' K
  obtain ⟨b, rfl⟩ : ∃ b, b' = c * b := ⟨b' / c, by field_simp⟩
  obtain ⟨e, rfl⟩ : ∃ e, e' = c * e := ⟨e' / c, by field_simp⟩
  obtain ⟨f, rfl⟩ : ∃ f, f' = f + g * e := ⟨f' - g * e, by ring⟩
  have hx : 0 < x := hz.trans hzx
  have p1 : 0 < (x - z) * (2 * x + z - 1) := mul_pos (by linarith) (by linarith)
  have p2 : 0 < (x - z) * (2 * x + z) := mul_pos (by linarith) (by linarith)
  have p3 : 0 < x * z := mul_pos hx hz
  have C := corner_oblique hc hh (k := (1 + g) / 2) (by linarith) K
  have r0 := fun μ0 μ1 hm => C 0 μ0 μ1 (-1) (-1) hm (by
    intro j; fin_cases j <;> simp [outX, outY, flip] <;> linarith only [hz, hzx])
  have r1 := fun μ0 μ1 hm => C 1 μ0 μ1 z (-(2 * x)) hm (by
    intro j; fin_cases j <;> simp [outX, outY, flip] <;> linarith)
  have r2 := fun μ0 μ1 hm => C 2 μ0 μ1 (-x) (x + z) hm (by
    intro j; fin_cases j <;> simp [outX, outY, flip] <;> linarith)
  have r5 := fun μ0 μ1 hm => C 5 μ0 μ1 (1 + z) (2 - 2 * x) hm (by
    intro j; fin_cases j <;> simp [outX, outY, flip] <;> linarith)
  have r4 := fun μ0 μ1 hm => C 4 μ0 μ1 (2 - x) (1 + x + z) hm (by
    intro j; fin_cases j <;> simp [outX, outY, flip] <;> linarith)
  have c1 := (r0 (-1) 0 (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).1 rfl
  have c2 := (r0 0 (-1) (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).1 rfl
  have c3 := (r2 (-1) 0 (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith only [hz, hzx])).1 rfl
  have c4 := (r2 (1 - x) (x + z) (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).1 rfl
  have c5 := (r5 z (-(2 * x - 1)) (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).1 rfl
  have c6 := (r5 1 1 (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).1 rfl
  have h1 : height x z 1 ≠ 0 := one_ne_zero
  have h4 : height x z 4 ≠ 0 := by change z - x ≠ 0; linarith
  have c7 := (r1 0 (-1) (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).2 h1
  have c8 := (r1 z (-(2 * x - 1)) (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).2 h1
  have c9 := (r4 1 1 (by intro j; fin_cases j <;> simp [outX, outY] <;> linarith)).2 h4
  clear r0 r1 r2 r4 r5 C K
  simp only [outX, outY, Matrix.cons_val, Matrix.cons_val_zero] at c1 c2 c3 c4 c5 c6
  obtain ⟨α, hα⟩ : ∃ α, α = a + g * b := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = c * γ' + g * d - g * α := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = d - g * b := ⟨_, rfl⟩
  rw [← hα] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  rw [← hγ, ← hδ] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have c9' : 0 ≤ α + γ + (b + δ) / 2 :=
    nonneg_of_mul_nonneg_right (by linarith only [c9] : 0 ≤ (1 - g) * (α + γ + (b + δ) / 2)) (by linarith only [hg1])
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := finish (a := α) (b := b) (c := γ) (d := δ) (e := e) (f := f) (k := (1 + g) / 2)
    (by linarith only [hc2, sq_nonneg g, pow_pos hc 2]) hz hzx hx1 hxz hg (by linarith only [c1]) (by linarith only [c2])
      (by linarith only [c3]) (by linarith only [c4]) (by linarith only [c5])
    (by linarith only [c6]) (by linarith only [c7]) (by linarith only [c8]) c9'
  obtain rfl : a = 0 := by linarith
  obtain rfl : d = 0 := by linarith
  have : γ' = 0 := (mul_eq_zero.1 (by linarith : c * γ' = 0)).resolve_left hc.ne'
  simp [this]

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
theorem exists_near (x₀ z₀ g₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ x z g : ℝ, |x - x₀| < δ → |z - z₀| < δ → |g - g₀| < δ →
    ∀ i, ‖model √((1 + g) / 2 - g ^ 2) g √((1 - g) / 2) x z i - model √((1 + g₀) / 2 - g₀ ^ 2) g₀ √((1 - g₀) / 2) x₀ z₀ i‖ < η := by
  have hev : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (x₀, z₀, g₀), ∀ i, ‖model √((1 + q.2.2) / 2 - q.2.2 ^ 2) q.2.2 √((1 - q.2.2) / 2) q.1 q.2.1 i
      - model √((1 + g₀) / 2 - g₀ ^ 2) g₀ √((1 - g₀) / 2) x₀ z₀ i‖ < η := by
    rw [eventually_all]
    intro i
    have h1 : Continuous fun q : ℝ × ℝ × ℝ =>
        model √((1 + q.2.2) / 2 - q.2.2 ^ 2) q.2.2 √((1 - q.2.2) / 2) q.1 q.2.1 i :=
      continuous_capSolid (by fun_prop) (by fun_prop) (continuous_vec (by fun_prop) (by fun_prop) (by fun_prop))
        (continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)) (continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)) i
    exact (h1.tendsto (x₀, z₀, g₀)).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun x z g ex ez eg i => hball (y := (x, z, g)) ?_ i⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt ex (max_lt ez eg)

/-- **The mirror cap.** Take a solid `capSolid x₀ z₀` with `0 < z₀ < x₀ < 1` and `1 < 2 x₀ + z₀`, where two unit edges at the apex have the product
`g₀`. The angle is a right angle (`g₀ = 0`) or an obtuse one with the conditions of `rigidAlong_cap`. Then there is a `δ > 0` with the following
property. Let `x`, `z`, `g` be within `δ` of `x₀`, `z₀`, `g₀`; for `g₀ = 0` the angles may be on either side of the right angle. If a shadow of
`capSolid x z` fits into its shadow at a view close to the mirror normal `p₀ - p₂`, even with contact, and the two rotations differ by less than `δ` in
each entry, then the offset is zero, and the fit is trivial or it is the mirror image of the trivial one. -/
theorem mirror_cap {x₀ z₀ g₀ : ℝ} (hz : 0 < z₀) (hzx : z₀ < x₀) (hx1 : x₀ < 1) (hxz : 1 < 2 * x₀ + z₀) (hg₀ : |g₀| < 1 / 4)
    (hg : g₀ = 0 ∨ g₀ < 0 ∧ 1 ≤ 2 * x₀ ∧ 0 ≤ g₀ * z₀ + (1 + g₀) / 2 * (2 * x₀ - 1) ∧ 0 < z₀ + g₀ * (2 * x₀ - 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g : ℝ, |x - x₀| < δ → |z - z₀| < δ → |g - g₀| < δ → ∀ p₀ p₁ p₂ : ℝ³, Edges g p₀ p₁ p₂ →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, (∀ i, |sh Ro (p₀ - p₂) i| < δ) → (∀ i j, |(Ri - Ro) i j| < δ) →
      ∀ o, (∀ i, o + sh Ri (capSolid x z p₀ p₁ p₂ i) ∈
        convexHull ℝ (Set.range fun j => sh Ro (capSolid x z p₀ p₁ p₂ j))) →
      o = 0 ∧ (Ri = Ro ∨ (sh Ri p₀ = sh Ro p₂ ∧ sh Ri p₁ = sh Ro p₁ ∧ sh Ri p₂ = sh Ro p₀)) := by
  have g1 := abs_lt.1 hg₀
  have g3 : g₀ ^ 2 ≤ 1 / 16 := by nlinarith only [g1]
  have k1 : 0 < (1 + g₀) / 2 - g₀ ^ 2 := by linarith
  have r0 : 0 < √((1 - g₀) / 2) := Real.sqrt_pos.2 (by linarith only [hz, hzx, hx1, g1])
  obtain ⟨η, hη, key⟩ := MirrorView.exists_radius (v := model √((1 + g₀) / 2 - g₀ ^ 2) g₀ √((1 - g₀) / 2) x₀ z₀) (σ := flip) (by
    intro i h0
    rw [(model_eq _ _ _ _ _ i).2.2] at h0
    replace h0 := (mul_eq_zero.1 h0).resolve_left r0.ne'
    have h1 : ¬ (x₀ - z₀ = 0) := by intro h; linarith
    have h2 : ¬ (z₀ - x₀ = 0) := by intro h; linarith
    fin_cases i <;> simp [height, h1, h2] at h0 <;> rfl)
    (rigidAlong_cap (Real.sqrt_pos.2 k1) r0 (Real.sq_sqrt k1.le) (by linarith) hz hzx hx1 hxz hg)
  obtain ⟨δ, hδ, hball⟩ := exists_near x₀ z₀ g₀ hη
  refine ⟨min (min δ (η / 4)) (1 / 4 - |g₀|), lt_min (by positivity) (by linarith), ?_⟩
  intro x z g ex ez eg p₀ p₁ p₂ E Ri hRi Ro hRo hU hd o hfit
  simp only [lt_min_iff] at ex ez eg hU hd
  have eg' : -(1 / 4) < g ∧ g < 1 / 4 := abs_lt.1 (by linarith only [abs_sub_abs_le_abs_sub g g₀, eg.2])
  have g2 : g ^ 2 ≤ 1 / 16 := by nlinarith only [eg']
  have hnear := hball x z g ex.1.1 ez.1.1 eg.1.1
  have hc : 0 < √((1 + g) / 2 - g ^ 2) := Real.sqrt_pos.2 (by linarith only [hz, hzx, hx1, eg', g2])
  have hh : 0 < √((1 - g) / 2) := Real.sqrt_pos.2 (by linarith only [hz, hzx, hx1, eg'])
  have hc2 := Real.sq_sqrt (by linarith only [hz, hzx, hx1, eg', g2] : 0 ≤ (1 + g) / 2 - g ^ 2)
  have hh2 := Real.sq_sqrt (by linarith only [hz, hzx, hx1, eg'] : 0 ≤ (1 - g) / 2)
  generalize √((1 + g) / 2 - g ^ 2) = c at hnear hc hc2
  generalize √((1 - g) / 2) = h at hnear hh hh2
  have hh1 : 1 ≤ 2 * h := by nlinarith only [eg', hh, hh2]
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
    linarith only [hη, h2, (hU i).1.2]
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
        linarith only [this]
      linarith only [hη, h1 0, h1 1, h1 2]) o (by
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
