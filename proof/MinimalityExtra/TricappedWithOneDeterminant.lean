module

public import MinimalityExtra.TricappedSweepViews
public import MinimalityExtra.NextToAHubEdge
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# One determinant for a tetrahedron with three caps

The hub is `0`, the base is `123` with the edge vectors `l`, `m`, `w` from the hub, `M = x 6 - x 0`, `y = w - m`, `z = w - l`, `lam = 1 - b₁₃ / d₁` and `s = z - lam • y`.
If `⟪m, s⟫ * ⟪m, M⟫ < ⟪m, m⟫ * ⟪s, M⟫`, then the solid is locally Rupert.

* `quad0635`: two inequalities from the quadrilateral `0 6 3 5`.
* `rows`: the four inequalities for the products that the proof uses.
* `outlines`: the eight outlines of the views next to the view at which `2` is level with the hub.
* `frame`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedSweep


namespace Minimality.OneDeterminant

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³}

/-- The conditions on the numbers of the caps. -/
structure Sizes (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop where
  h2 : 1 ≤ d 2
  u1 : d 2 < b 2 1
  c13 : b 1 3 < d 1
  c23 : b 2 3 < d 2
  n : d 1 < b 1 2 + b 1 3
  top : 1 < d 1 + d 2 - b 2 3
  side : b 2 3 * (1 - d 1 + b 1 3) < d 2 * b 1 3

theorem coords (F : Frame x d b e f g) (p : Fin 3 → ℝ) : ⟪e, vec x p⟫ = p 0 ∧ ⟪f, vec x p⟫ = p 1 ∧ ⟪g, vec x p⟫ = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vec, inner_add_right, real_inner_smul_right, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] <;> ring

/-- The face `036` is visible. -/
theorem p036 (hS : Solid x) (F : Frame x d b e f g) {y1 y2 : ℝ} (ce : ⟪e, u⟫ = -y1) (cf : ⟪f, u⟫ = -y2)
    (h : 0 < d 2 * y1 + b 2 1 * y2) : Front x {0, 3, 6} u := by
  obtain ⟨-, -, -, s4, -⟩ := F.signs
  refine front_of (hS {0, 3, 6} (by decide)) (fun m hm => ?_) h
  obtain ⟨K, K0, k⟩ := s4 m hm
  exact ⟨K, K0, by rw [k u, ce, cf]; ring⟩

/-- **The quadrilateral `0 6 3 5`.** In the view `a l + c m + (1 - a - c) w` it is the outline, and then `6` and `5` are not lower than the hub. -/
theorem quad0635 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {a c : ℝ} (ha : a < d 1) (hc : c < d 2) (s : 0 < a + c - 1)
    (p35 : 0 < a * b 1 2 + c * d 1) (p36 : 0 < a * d 2 + c * b 2 1) (p25 : 0 < d 1 * (a + c - 1) - b 1 3 * a) (p16 : 0 < d 2 * (a + c - 1) - b 2 3 * c) :
    0 ≤ ⟪x 6 - x 0, vec x ![a, c, 1 - a - c]⟫ ∧ 0 ≤ ⟪x 5 - x 0, vec x ![a, c, 1 - a - c]⟫ := by
  obtain ⟨ce, cf, cg⟩ := coords F ![a, c, 1 - a - c]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ce cf cg
  have H := faces_at (u := vec x ![a, c, 1 - a - c]) (y1 := -a) (y2 := -c) (y3 := a + c - 1) hS F (by rw [ce, neg_neg]) (by rw [cf, neg_neg]) (by rw [cg]; ring)
  have s035 : Back x {0, 3, 5} (vec x ![a, c, 1 - a - c]) := H.n035 (by linarith)
  have s036 : Back x {0, 3, 6} (vec x ![a, c, 1 - a - c]) := H.n036 (by linarith)
  have s025 : Front x {0, 2, 5} (vec x ![a, c, 1 - a - c]) := H.p025 (by linarith)
  have s016 : Front x {0, 1, 6} (vec x ![a, c, 1 - a - c]) := H.p016 (by linarith)
  have s235 : Front x {2, 3, 5} (vec x ![a, c, 1 - a - c]) := H.p235 (by linarith)
  have s136 : Front x {1, 3, 6} (vec x ![a, c, 1 - a - c]) := H.p136 (by linarith)
  have V0 : vec x ![a, c, 1 - a - c] ≠ 0 := fun h => by
    rw [h, inner_zero_right] at ce cf cg; linarith
  have hO : HasOutline x (vec x ![a, c, 1 - a - c]) ![0, 6, 3, 5] := by
    refine ⟨V0, fun i => ?_⟩
    fin_cases i
    exacts [edge s016 s036 0 6, edge s136 s036 6 3, edge s235 s035 3 5, edge s025 s035 5 0]
  -- the direction of the view in terms of `6`, `5` and `3`
  obtain ⟨Δ, eΔ⟩ : ∃ Δ, Δ = b 1 2 * b 2 1 - d 1 * d 2 := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by have := F.T.ij; linarith
  obtain ⟨p, ep⟩ : ∃ p, p = (a * b 1 2 + c * d 1) / Δ := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = (a * d 2 + c * b 2 1) / Δ := ⟨_, rfl⟩
  have p0 : 0 < p := ep ▸ div_pos p35 Δ0
  have q0 : 0 < q := eq ▸ div_pos p36 Δ0
  have ka : b 2 1 * p - d 1 * q = a := by
    rw [ep, eq]; field_simp; rw [eΔ]; ring
  have kc : -(d 2) * p + b 1 2 * q = c := by
    rw [ep, eq]; field_simp; rw [eΔ]; ring
  obtain ⟨C, eC⟩ : ∃ C, C = b 2 3 * p + b 1 3 * q + (a + c - 1) := ⟨_, rfl⟩
  have C0 : 0 < C := by
    have := mul_pos F.T.cj.b1 p0
    have := mul_pos F.T.ci.b1 q0
    linarith
  have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have eD2 : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
  have v : vec x ![a, c, 1 - a - c] = (p * D d b 2 1 3) • (x 6 - x 0) + (q * D d b 1 2 3) • (x 5 - x 0) - C • (x 3 - x 0) := by
    rw [mul_smul, mul_smul, F.T.cj.eq, F.T.ci.eq, eC, ← ka, ← kc]
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  have key := congrArg (fun z => ⟪vec x ![a, c, 1 - a - c], z⟫) v
  simp only [inner_sub_right _ _ (C • _), inner_add_right, real_inner_smul_right] at key
  have hs : C < p * D d b 2 1 3 + q * D d b 1 2 3 := by
    have e : p * D d b 2 1 3 + q * D d b 1 2 3 - C = p + q + 1 := by
      rw [eD1, eD2, eC, ← ka, ← kc]; ring
    linarith
  have h := Minimality.LevelOfACorner.diagonal (i := 6) (j := 3) (k := 5) (by decide) hO hN (A := p * D d b 2 1 3) (B := q * D d b 1 2 3) (C := C)
    (mul_pos p0 F.T.cj.D0) (mul_pos q0 F.T.ci.D0) C0 hs (by linear_combination -key)
  exact ⟨by rw [real_inner_comm]; exact h.1, by rw [real_inner_comm]; exact h.2⟩

/-- `6` is not lower than the hub in the view `w - d₂ y - d₁ z`. -/
theorem top_row (hS : Solid x) (F : Frame x d b e f g) (S : Sizes d b) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪x 6 - x 0, vec x ![d 1, d 2, 1 - d 1 - d 2]⟫ := by
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have c : Continuous fun t => ⟪x 6 - x 0, vec x ![d 1 - t, d 2 - t, 1 - (d 1 - t) - (d 2 - t)]⟫ := by
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop
  have h0 := lim0 c ?_
  · simpa only [sub_zero] using h0
  have n0 : 0 < d 1 + d 2 - 1 := by linarith [S.top, F.T.cj.b1]
  have p35 : 0 < d 1 * b 1 2 + d 2 * d 1 := add_pos (mul_pos P F.T.ci.b0) (mul_pos d2 P)
  have p36 : 0 < d 1 * d 2 + d 2 * b 2 1 := add_pos (mul_pos P d2) (mul_pos d2 F.T.cj.b0)
  have p25 : 0 < d 1 * (d 1 + d 2 - 1) - b 1 3 * d 1 := by
    have := mul_pos P (show 0 < d 1 + d 2 - 1 - b 1 3 by linarith [S.c13, S.h2])
    linarith
  have p16 : 0 < d 2 * (d 1 + d 2 - 1) - b 2 3 * d 2 := by
    have := mul_pos d2 (show 0 < d 1 + d 2 - 1 - b 2 3 by linarith [S.top])
    linarith
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < d 1 - t + (d 2 - t) - 1 ∧ 0 < (d 1 - t) * b 1 2 + (d 2 - t) * d 1 ∧
      0 < (d 1 - t) * d 2 + (d 2 - t) * b 2 1 ∧ 0 < d 1 * (d 1 - t + (d 2 - t) - 1) - b 1 3 * (d 1 - t) ∧
      0 < d 2 * (d 1 - t + (d 2 - t) - 1) - b 2 3 * (d 2 - t) := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    refine (ev0 (f := fun t => d 1 - t + (d 2 - t) - 1) (by fun_prop) (by simpa using n0)).and ?_
    refine (ev0 (f := fun t => (d 1 - t) * b 1 2 + (d 2 - t) * d 1) (by fun_prop) (by simpa using p35)).and ?_
    refine (ev0 (f := fun t => (d 1 - t) * d 2 + (d 2 - t) * b 2 1) (by fun_prop) (by simpa using p36)).and ?_
    refine (ev0 (f := fun t => d 1 * (d 1 - t + (d 2 - t) - 1) - b 1 3 * (d 1 - t)) (by fun_prop) (by simpa using p25)).and ?_
    exact ev0 (f := fun t => d 2 * (d 1 - t + (d 2 - t) - 1) - b 2 3 * (d 2 - t)) (by fun_prop) (by simpa using p16)
  refine near.mono fun t ⟨t0, h1, h2, h3, h4, h5⟩ => ?_
  have t0' : 0 < t := t0
  exact (quad0635 hS F hN (a := d 1 - t) (c := d 2 - t) (by linarith) (by linarith) h1 h2 h3 h4 h5).1

/-- The angle of the triangle `0 5 2` at `5` is not acute. -/
theorem cap_angle_row (hS : Solid x) (F : Frame x d b e f g) (S : Sizes d b) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪x 5 - x 0, vec x ![d 1, 1 - d 1 + b 1 3, -(b 1 3)]⟫ := by
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have B13 := F.T.ci.b1
  obtain ⟨k, ek⟩ : ∃ k, k = 1 - d 1 + b 1 3 := ⟨_, rfl⟩
  rw [← ek]
  have c : Continuous fun t => ⟪x 5 - x 0, vec x ![d 1 - t, k + t, 1 - (d 1 - t) - (k + t)]⟫ := by
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop
  have h0 := lim0 c ?_
  · have e3 : 1 - (d 1 - 0) - (k + 0) = -(b 1 3) := by rw [ek]; ring
    rwa [e3, sub_zero, add_zero] at h0
  have D1 : 0 < b 1 2 + k := by have := F.T.ci.D0; simp only [D] at this; linarith
  have kd : k < d 2 := by linarith [S.c13, S.n, S.h2]
  have p35 : 0 < d 1 * b 1 2 + k * d 1 := by have := mul_pos P D1; linarith
  have p16 : 0 < d 2 * b 1 3 - b 2 3 * k := by have := S.side; rw [← ek] at this; linarith
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < d 2 - (k + t) ∧ 0 < (d 1 - t) * b 1 2 + (k + t) * d 1 ∧
      0 < d 2 * (d 1 - t + (k + t) - 1) - b 2 3 * (k + t) := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    refine (ev0 (f := fun t => d 2 - (k + t)) (by fun_prop) (by simpa using kd)).and ?_
    refine (ev0 (f := fun t => (d 1 - t) * b 1 2 + (k + t) * d 1) (by fun_prop) (by simpa using p35)).and ?_
    refine ev0 (f := fun t => d 2 * (d 1 - t + (k + t) - 1) - b 2 3 * (k + t)) (by fun_prop) ?_
    have e : d 2 * (d 1 - 0 + (k + 0) - 1) = d 2 * b 1 3 := by rw [ek]; ring
    rw [e, add_zero]; exact p16
  have sum : ∀ t : ℝ, d 1 - t + (k + t) - 1 = b 1 3 := fun t => by rw [ek]; ring
  have r25 : ∀ t : ℝ, 0 < t → 0 < d 1 * (d 1 - t + (k + t) - 1) - b 1 3 * (d 1 - t) := fun t t0 => by
    rw [sum]; have := mul_pos B13 t0; linarith
  rcases le_or_gt 0 (d 1 * d 2 + k * b 2 1) with h36 | h36
  · refine near.mono fun t ⟨t0, h1, h2, h3⟩ => ?_
    have t0' : 0 < t := t0
    have q : 0 < (d 1 - t) * d 2 + (k + t) * b 2 1 := by
      have := mul_pos t0' (sub_pos.2 S.u1); linarith
    exact (quad0635 hS F hN (a := d 1 - t) (c := k + t) (by linarith) (by linarith) (by rw [sum]; exact B13) h2 q (r25 t t0') h3).2
  · -- the face `036` is visible, and the outline is the triangle `0 3 5`
    have ev36 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -((d 1 - t) * d 2 + (k + t) * b 2 1) :=
      ev0 (f := fun t => -((d 1 - t) * d 2 + (k + t) * b 2 1)) (by fun_prop) (by simp only [sub_zero, add_zero]; linarith)
    obtain ⟨t, ⟨t0, h1, h2, -⟩, h4⟩ := (near.and ev36).exists
    have t0' : 0 < t := t0
    obtain ⟨ce, cf, cg⟩ := coords F ![d 1 - t, k + t, 1 - (d 1 - t) - (k + t)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ce cf cg
    obtain ⟨V, eV⟩ : ∃ V, V = vec x ![d 1 - t, k + t, 1 - (d 1 - t) - (k + t)] := ⟨_, rfl⟩
    rw [← eV] at ce cf cg
    have H := faces_at (u := V) (y1 := -(d 1 - t)) (y2 := -(k + t)) (y3 := d 1 - t + (k + t) - 1) hS F (by rw [ce, neg_neg]) (by rw [cf, neg_neg]) (by rw [cg]; ring)
    have s036 : Front x {0, 3, 6} V := p036 hS F (y1 := -(d 1 - t)) (y2 := -(k + t)) (by rw [ce, neg_neg]) (by rw [cf, neg_neg]) (by linarith)
    have s035 : Back x {0, 3, 5} V := H.n035 (by linarith)
    have s025 : Front x {0, 2, 5} V := H.p025 (by linarith [r25 t t0'])
    have s235 : Front x {2, 3, 5} V := H.p235 (by linarith)
    have V0 : V ≠ 0 := fun h => by
      rw [h, inner_zero_right] at ce cf cg
      have := sum t; linarith
    have h01 : (0 : Fin 7) ≠ 3 := by decide
    have h12 : (3 : Fin 7) ≠ 5 := by decide
    have h20 : (5 : Fin 7) ≠ 0 := by decide
    exact absurd (triangularShadowLocally _ (triangular V0 hS.injective h01 h12 h20 (edge s036 s035 0 3) (edge s235 s035 3 5) (edge s025 s035 5 0))) hN

/-- The inequalities for the products that the proof uses. -/
structure Rows (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop where
  My : 0 < ⟪x 6 - x 0, yv x⟫
  Mz : 0 ≤ ⟪x 6 - x 0, zv x⟫
  Mzy : ⟪x 6 - x 0, zv x⟫ ≤ (1 - b 1 3 / d 1) * ⟪x 6 - x 0, yv x⟫
  Mm : 0 ≤ ⟪x 2 - x 0, x 6 - x 0⟫
  Lm : 0 < ⟪x 2 - x 0, x 5 - x 0⟫

theorem rows (hS : Solid x) (F : Frame x d b e f g) (S : Sizes d b) (hN : ¬ IsLocallyRupert (univ.image x)) : Rows x d b := by
  have hx := hS.injective
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have B13 := F.T.ci.b1
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  have c31 : d 3 < b 3 1 := by
    have k : d 3 * d 1 < b 3 1 * d 1 := by
      have := mul_lt_mul_of_pos_right S.c13 B31
      have := F.T.ik; linarith
    exact lt_of_mul_lt_mul_right k P.le
  have c32 : d 3 < b 3 2 := by
    have k : d 3 * d 2 < b 3 2 * d 2 := by
      have := mul_lt_mul_of_pos_right S.c23 B32
      have := F.T.jk; linarith
    exact lt_of_mul_lt_mul_right k d2.le
  have e31 : x 3 - x 1 = zv x := by simp only [zv]; abel
  have e32 : x 3 - x 2 = yv x := by simp only [yv]; abel
  -- `0 < w · y`
  have wy : 0 < ⟪x 3 - x 0, yv x⟫ := by
    have := Minimality.PathInTheBasePlane.acute_base F.T hx hN S.u1 c32
    have e : yv x = (x 3 - x 0) - (x 2 - x 0) := rfl
    rw [e, inner_sub_right, real_inner_comm (x 2 - x 0) (x 3 - x 0)]; linarith
  have slope := Minimality.PathInTheBasePlane.slope_le F.T hx hN S.u1
  rw [e31, e32] at slope
  have My : 0 < ⟪x 6 - x 0, yv x⟫ := by
    have k := F.T.cj.inner (yv x)
    have D0 := F.T.cj.D0
    have eD : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
    have l1 : ⟪yv x, x 1 - x 0⟫ = ⟪x 3 - x 0, yv x⟫ - ⟪yv x, zv x⟫ := by
      rw [real_inner_comm (yv x) (x 3 - x 0), ← inner_sub_right]; congr 1; simp only [zv]; abel
    have l2 : ⟪yv x, x 2 - x 0⟫ = ⟪x 3 - x 0, yv x⟫ - ⟪yv x, yv x⟫ := by
      rw [real_inner_comm (yv x) (x 3 - x 0), ← inner_sub_right]; congr 1; simp only [yv]; abel
    rw [l1, l2, real_inner_comm (x 3 - x 0) (yv x), eD] at k
    rw [real_inner_comm]
    refine pos_of_mul_pos_right (a := 1 - d 2 + b 2 1 + b 2 3) ?_ (eD ▸ D0.le)
    have t1 := mul_pos (show 0 < b 2 1 - d 2 + d 2 * (b 2 3 / d 2) * 1 by
      have : d 2 * (b 2 3 / d 2) = b 2 3 := by field_simp
      rw [this]; linarith [S.u1]) wy
    have e : d 2 * (b 2 3 / d 2) = b 2 3 := by field_simp
    rw [e, mul_one] at t1
    rw [k]
    linarith
  have Mz : 0 ≤ ⟪x 6 - x 0, zv x⟫ := by
    have := inner_cap_nonneg F.T.rot.rot hx hN c31.le
    rwa [e31] at this
  have Mzy : ⟪x 6 - x 0, zv x⟫ ≤ (1 - b 1 3 / d 1) * ⟪x 6 - x 0, yv x⟫ := by
    have al : b 1 3 / d 1 ≤ 1 := (div_le_one P).2 S.c13.le
    have ea : d 1 * (b 1 3 / d 1) = b 1 3 := by field_simp
    have h1 : d 3 ≤ b 3 1 * (b 1 3 / d 1) := by
      rw [mul_div_assoc', le_div_iff₀ P]; have := F.T.ik; linarith
    obtain ⟨-, k, -⟩ := interval F.T.rot.swap hx hN c31 (s := b 1 3 / d 1) h1 al ea.le
    have v : view x 2 1 3 (1 - b 1 3 / d 1) (b 1 3 / d 1) = (1 - b 1 3 / d 1) • yv x - zv x := by simp only [view, yv, zv]; module
    rw [v, inner_sub_right, real_inner_smul_right] at k
    linarith
  have Mm : 0 ≤ ⟪x 2 - x 0, x 6 - x 0⟫ := by
    have t := top_row hS F S hN
    have v : vec x ![d 1, d 2, 1 - d 1 - d 2] = (x 3 - x 0) - d 2 • yv x - d 1 • zv x := by
      simp only [vec, yv, zv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    rw [v, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at t
    have e : x 2 - x 0 = (x 3 - x 0) - yv x := by simp only [yv]; abel
    rw [e, inner_sub_left, real_inner_comm (x 6 - x 0) (x 3 - x 0), real_inner_comm (x 6 - x 0) (yv x)]
    have t1 := mul_nonneg (sub_nonneg.2 S.h2) My.le
    have t2 := mul_nonneg P.le Mz
    linarith
  have Lm : 0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by
    have t := cap_angle_row hS F S hN
    have v : vec x ![d 1, 1 - d 1 + b 1 3, -(b 1 3)] = D d b 1 2 3 • ((x 2 - x 0) - (x 5 - x 0)) := by
      rw [smul_sub, F.T.ci.eq]
      simp only [vec, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    rw [v, real_inner_smul_right, inner_sub_right] at t
    have L0 : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
    have LL := real_inner_self_pos.2 L0
    have := nonneg_of_mul_nonneg_right t F.T.ci.D0
    rw [real_inner_comm (x 2 - x 0) (x 5 - x 0)] at this
    linarith
  exact ⟨My, Mz, Mzy, Mm, Lm⟩

/-- **The outlines.** The faces that do not change, and the three that may. In each of the eight cases the view is unimodal. -/
theorem outlines (hu : u ≠ 0) (f123 : Front x {1, 2, 3} u) (p035 : Front x {0, 3, 5} u) (p025 : Front x {0, 2, 5} u)
    (n016 : Back x {0, 1, 6} u) (n024 : Back x {0, 2, 4} u) (n014 : Back x {0, 1, 4} u) (s36 : Front x {0, 3, 6} u ∨ Back x {0, 3, 6} u)
    (s136 : Front x {1, 3, 6} u ∨ Back x {1, 3, 6} u) (s124 : Front x {1, 2, 4} u ∨ Back x {1, 2, 4} u)
    (h2 : ⟪x 2, u⟫ < ⟪x 0, u⟫) (h6 : ⟪x 0, u⟫ < ⟪x 6, u⟫) (h3 : ⟪x 0, u⟫ < ⟪x 3, u⟫) (h13 : ⟪x 1, u⟫ < ⟪x 3, u⟫) (h16 : ⟪x 1, u⟫ < ⟪x 6, u⟫)
    (h4 : ⟪x 4, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 4, u⟫ < ⟪x 2, u⟫) : IsLocallyRupert (univ.image x) := by
  rcases s36 with s36 | s36 <;> rcases s136 with s136 | s136 <;> rcases s124 with s124 | s124
  · refine unimodal (u := u) (k := 4) (l := ![0, 6, 1, 4, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge s36 n016 0 6, edge s136 n016 6 1, edge s124 n014 1 4, edge s124 n024 4 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h6, absurd rfl i1, absurd rfl i2, h4, Or.inr h2]
  · refine unimodal (u := u) (k := 3) (l := ![0, 6, 1, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge s36 n016 0 6, edge s136 n016 6 1, edge f123 s124 1 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h6, absurd rfl i1, absurd rfl i2, Or.inr h2]
  · refine unimodal (u := u) (k := 5) (l := ![0, 6, 3, 1, 4, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge s36 n016 0 6, edge s36 s136 6 3, edge f123 s136 3 1, edge s124 n014 1 4, edge s124 n024 4 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h6, absurd rfl i1, absurd rfl i2, Or.inl h13, h4, Or.inr h2]
  · refine unimodal (u := u) (k := 4) (l := ![0, 6, 3, 1, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge s36 n016 0 6, edge s36 s136 6 3, edge f123 s136 3 1, edge f123 s124 1 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h6, absurd rfl i1, absurd rfl i2, Or.inl h13, Or.inr h2]
  · refine unimodal (u := u) (k := 5) (l := ![0, 3, 6, 1, 4, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge p035 s36 0 3, edge s136 s36 3 6, edge s136 n016 6 1, edge s124 n014 1 4, edge s124 n024 4 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h3, absurd rfl i1, absurd rfl i2, Or.inl h16, h4, Or.inr h2]
  · refine unimodal (u := u) (k := 4) (l := ![0, 3, 6, 1, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge p035 s36 0 3, edge s136 s36 3 6, edge s136 n016 6 1, edge f123 s124 1 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h3, absurd rfl i1, absurd rfl i2, Or.inl h16, Or.inr h2]
  · refine unimodal (u := u) (k := 4) (l := ![0, 3, 1, 4, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge p035 s36 0 3, edge f123 s136 3 1, edge s124 n014 1 4, edge s124 n024 4 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h3, absurd rfl i1, absurd rfl i2, h4, Or.inr h2]
  · refine unimodal (u := u) (k := 3) (l := ![0, 3, 1, 2]) (by norm_num) (by decide) hu (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge p035 s36 0 3, edge f123 s136 3 1, edge f123 s124 1 2, edge p025 n024 2 0]
    · fin_cases i
      exacts [Or.inr h3, absurd rfl i1, absurd rfl i2, Or.inr h2]

/-- An affine function that is not zero has no zero just after `t₀`. -/
theorem affine_ne {c₀ c₁ t₀ : ℝ} (h : c₀ ≠ 0 ∨ c₁ ≠ 0) : ∀ᶠ t in 𝓝[>] t₀, c₀ + c₁ * t ≠ 0 := by
  by_cases k : c₁ = 0
  · exact Eventually.of_forall fun t => by simpa [k] using h.resolve_right (not_not.2 k)
  have r : ∀ t, t ≠ -c₀ / c₁ → c₀ + c₁ * t ≠ 0 := fun t ht h' => ht (by rw [eq_div_iff k]; linarith)
  rcases le_or_gt (-c₀ / c₁) t₀ with g | g
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact r t (g.trans_lt ht).ne'
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds g)] with t ht
    exact r t (ne_of_lt ht)

theorem ev_at {h : ℝ → ℝ} {t₀ : ℝ} (hc : Continuous h) (h0 : 0 < h t₀) : ∀ᶠ t in 𝓝[>] t₀, 0 < h t :=
  (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt h0

/-- **The theorem, in a frame.** -/
theorem frame (hS : Solid x) (F : Frame x d b e f g) (S : Sizes d b) (hN : ¬ IsLocallyRupert (univ.image x))
    (det : ⟪x 2 - x 0, zv x - (1 - b 1 3 / d 1) • yv x⟫ * ⟪x 2 - x 0, x 6 - x 0⟫ <
      ⟪x 2 - x 0, x 2 - x 0⟫ * ⟪zv x - (1 - b 1 3 / d 1) • yv x, x 6 - x 0⟫) : False := by
  have R := rows hS F S hN
  have hx := hS.injective
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have B13 := F.T.ci.b1
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  obtain ⟨α, eα⟩ : ∃ α, α = b 1 3 / d 1 := ⟨_, rfl⟩
  have α0 : 0 < α := eα ▸ div_pos B13 P
  have α1 : α < 1 := eα ▸ (div_lt_one P).2 S.c13
  have αd : α * d 1 = b 1 3 := by rw [eα]; field_simp
  obtain ⟨lam, el⟩ : ∃ lam, lam = 1 - α := ⟨_, rfl⟩
  have lam0 : 0 < lam := by linarith
  obtain ⟨s, es⟩ : ∃ s, s = zv x - lam • yv x := ⟨_, rfl⟩
  rw [← eα, ← el, ← es] at det
  obtain ⟨mm, emm⟩ : ∃ mm, mm = ⟪x 2 - x 0, x 2 - x 0⟫ := ⟨_, rfl⟩
  obtain ⟨a, ea⟩ : ∃ a, a = -⟪x 2 - x 0, s⟫ := ⟨_, rfl⟩
  have mm0 : 0 < mm := emm ▸ real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have sM : ⟪s, x 6 - x 0⟫ ≤ 0 := by
    rw [es, inner_sub_left, real_inner_smul_left, real_inner_comm (x 6 - x 0) (zv x), real_inner_comm (x 6 - x 0) (yv x)]
    have := R.Mzy; rw [← eα, ← el] at this; linarith
  rw [← emm, show ⟪x 2 - x 0, s⟫ = -a by linarith] at det
  have h1 : 0 < a * ⟪x 2 - x 0, x 6 - x 0⟫ + mm * ⟪s, x 6 - x 0⟫ := by linarith
  have aM : 0 < a * ⟪x 2 - x 0, x 6 - x 0⟫ := by
    have := mul_nonpos_of_nonneg_of_nonpos mm0.le sM; linarith
  have mM : 0 < ⟪x 2 - x 0, x 6 - x 0⟫ := lt_of_le_of_ne R.Mm fun h => by rw [← h, mul_zero] at aM; exact lt_irrefl _ aM
  have a0 : 0 < a := pos_of_mul_pos_left aM mM.le
  obtain ⟨t₀, et⟩ : ∃ t₀, t₀ = mm / a := ⟨_, rfl⟩
  have t00 : 0 < t₀ := et ▸ div_pos mm0 a0
  have ta : t₀ * a = mm := by rw [et]; field_simp
  -- `n t₀ > 1`
  have nt : d 1 < t₀ * (b 1 2 + b 1 3 - d 1) := by
    have k := F.T.ci.inner (x 2 - x 0)
    have pos := mul_pos F.T.ci.D0 R.Lm
    have es' : ⟪x 2 - x 0, s⟫ = lam * mm - ⟪x 2 - x 0, x 1 - x 0⟫ + α * ⟪x 2 - x 0, x 3 - x 0⟫ := by
      have v : s = lam • (x 2 - x 0) - (x 1 - x 0) + α • (x 3 - x 0) := by rw [es, el]; simp only [yv, zv]; module
      rw [v, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, emm]
    have key : d 1 * a < mm * (b 1 2 + b 1 3 - d 1) := by
      rw [k, ← emm] at pos
      have e : mm * (b 1 2 + b 1 3 - d 1) - d 1 * a =
          -(d 1) * ⟪x 2 - x 0, x 1 - x 0⟫ + b 1 2 * mm + b 1 3 * ⟪x 2 - x 0, x 3 - x 0⟫ := by
        rw [ea, es', el, ← αd]; ring
      linarith
    refine lt_of_mul_lt_mul_right (a := a) ?_ a0.le
    have e : t₀ * (b 1 2 + b 1 3 - d 1) * a = mm * (b 1 2 + b 1 3 - d 1) := by rw [← ta]; ring
    linarith
  -- the heights along `m + t s`
  obtain ⟨H, eH⟩ : ∃ H : ℝ → Fin 7 → ℝ, H = fun t i => ⟪x i - x 0, (x 2 - x 0) + t • s⟫ := ⟨_, rfl⟩
  have eq : ∀ t, (x 2 - x 0) + t • s = vec x ![-t, 1 + lam * t, α * t] := fun t => by
    rw [es, el]; simp only [vec, yv, zv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  have cH : ∀ i, Continuous fun t => H t i := fun i => by rw [eH]; fun_prop
  have H2 : ∀ t, H t 2 = mm - t * a := fun t => by
    rw [eH]; simp only; rw [inner_add_right, real_inner_smul_right, ← emm, ea]; ring
  have H20 : H t₀ 2 = 0 := by rw [H2, ta, sub_self]
  have H6 : 0 < H t₀ 6 := by
    have e : H t₀ 6 = ⟪x 2 - x 0, x 6 - x 0⟫ + t₀ * ⟪s, x 6 - x 0⟫ := by
      rw [eH]; simp only
      rw [inner_add_right, real_inner_smul_right, real_inner_comm (x 6 - x 0), real_inner_comm (x 6 - x 0) s]
    refine pos_of_mul_pos_right (a := a) ?_ a0.le
    rw [e]
    have e2 : a * (t₀ * ⟪s, x 6 - x 0⟫) = mm * ⟪s, x 6 - x 0⟫ := by rw [← ta]; ring
    linarith
  have sq : H t₀ 1 < α * H t₀ 3 := by
    have v0 : (x 2 - x 0) + t₀ • s ≠ 0 := fun h => by
      have k := (coords F ![-t₀, 1 + lam * t₀, α * t₀]).2.1
      rw [← eq, h, inner_zero_right] at k
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at k
      linarith [mul_pos lam0 t00]
    have k : ⟪(x 2 - x 0) + t₀ • s, (x 2 - x 0) + t₀ • s⟫ = -t₀ * H t₀ 1 + (1 + lam * t₀) * H t₀ 2 + α * t₀ * H t₀ 3 := by
      rw [show ⟪(x 2 - x 0) + t₀ • s, (x 2 - x 0) + t₀ • s⟫ = ⟪vec x ![-t₀, 1 + lam * t₀, α * t₀], (x 2 - x 0) + t₀ • s⟫ by rw [← eq]]
      simp only [eH, vec, inner_add_left, real_inner_smul_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have p := real_inner_self_pos.2 v0
    rw [k, H20] at p
    refine lt_of_mul_lt_mul_left (a := t₀) ?_ t00.le
    linarith
  have cap : ∀ (i j k p : Fin 7), Cap x d b i j k p → D d b i j k * H t₀ p = -(d i) * H t₀ i + b i j * H t₀ j + b i k * H t₀ k := fun i j k p C => by
    have := C.inner ((x 2 - x 0) + t₀ • s)
    rw [eH]; simpa only [real_inner_comm ((x 2 - x 0) + t₀ • s)] using this
  have c6 := cap _ _ _ _ F.T.cj
  have c4 := cap _ _ _ _ F.T.ck
  rw [H20] at c6 c4
  have eD2 : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have H3 : 0 < H t₀ 3 := by
    by_contra h
    have h' := not_lt.1 h
    have l0 : H t₀ 1 < 0 := sq.trans_le (mul_nonpos_of_nonneg_of_nonpos α0.le h')
    have := mul_neg_of_pos_of_neg B21 l0
    have := mul_nonpos_of_nonneg_of_nonpos B23.le h'
    have := mul_pos F.T.cj.D0 H6
    linarith
  have H13 : H t₀ 1 < H t₀ 3 := sq.trans (by have := mul_lt_mul_of_pos_right α1 H3; linarith)
  have H16 : H t₀ 1 < H t₀ 6 := by
    rcases le_or_gt (H t₀ 1) 0 with h | h
    · exact h.trans_lt H6
    refine sub_pos.1 (pos_of_mul_pos_right (a := D d b 2 1 3) ?_ F.T.cj.D0.le)
    have t1 := mul_nonneg (sub_nonneg.2 S.h2) h.le
    have t2 := mul_lt_mul_of_pos_left H13 B23
    have e : D d b 2 1 3 * (H t₀ 6 - H t₀ 1) = (d 2 - 1) * H t₀ 1 + (b 2 3 * H t₀ 3 - b 2 3 * H t₀ 1) := by
      rw [mul_sub, c6, eD2]; ring
    linarith
  have c32 : d 3 < b 3 2 := by
    have k : d 3 * d 2 < b 3 2 * d 2 := by
      have := mul_lt_mul_of_pos_right S.c23 B32
      have := F.T.jk; linarith
    exact lt_of_mul_lt_mul_right k d2.le
  have H4 : H t₀ 4 < H t₀ 1 ∨ H t₀ 4 < H t₀ 2 := by
    rcases le_or_gt (H t₀ 1) 0 with h | h
    · refine Or.inr (H20 ▸ neg_of_mul_neg_right (a := D d b 3 1 2) ?_ F.T.ck.D0.le)
      have := mul_nonpos_of_nonneg_of_nonpos B31.le h
      have := mul_pos d3 H3
      linarith
    · refine Or.inl (sub_pos.1 (pos_of_mul_pos_right (a := D d b 3 1 2) ?_ F.T.ck.D0.le))
      have t1 := mul_pos (show 0 < 1 - d 3 + b 3 2 by linarith) h
      have t2 := mul_pos d3 H3
      have e : D d b 3 1 2 * (H t₀ 1 - H t₀ 4) = (1 - d 3 + b 3 2) * H t₀ 1 + d 3 * H t₀ 3 := by
        rw [mul_sub, c4, eD3]; ring
      linarith
  -- a little after `t₀`, away from the three walls
  have later : ∀ᶠ t in 𝓝[>] t₀, t₀ < t ∧ 0 < H t 6 ∧ 0 < H t 3 ∧ 0 < H t 3 - H t 1 ∧ 0 < H t 6 - H t 1 ∧ (0 < H t 1 - H t 4 ∨ 0 < H t 2 - H t 4) ∧
      -(b 2 1) + (d 2 - b 2 1 * lam) * t ≠ 0 ∧ (d 2 - 1) + -lam * t ≠ 0 ∧ d 3 + -α * t ≠ 0 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    refine (ev_at (cH 6) H6).and ((ev_at (cH 3) H3).and ?_)
    refine (ev_at ((cH 3).sub (cH 1)) (sub_pos.2 H13)).and ((ev_at ((cH 6).sub (cH 1)) (sub_pos.2 H16)).and ?_)
    refine Filter.Eventually.and ?_ ((affine_ne (Or.inl (neg_ne_zero.2 B21.ne'))).and
      ((affine_ne (Or.inr (neg_ne_zero.2 lam0.ne'))).and (affine_ne (Or.inl d3.ne'))))
    rcases H4 with h | h
    · exact (ev_at ((cH 1).sub (cH 4)) (sub_pos.2 h)).mono fun _ h => Or.inl h
    · exact (ev_at ((cH 2).sub (cH 4)) (sub_pos.2 h)).mono fun _ h => Or.inr h
  obtain ⟨t, tt, g6, g3, g13, g16, g4, w1, w2, w3⟩ := later.exists
  have t0 : 0 < t := t00.trans tt
  have g2 : H t 2 < 0 := by
    rw [H2, ← ta]; have := mul_lt_mul_of_pos_right tt a0; linarith
  have nt' : d 1 < t * (b 1 2 + b 1 3 - d 1) := nt.trans (mul_lt_mul_of_pos_right tt (by linarith [S.n]))
  -- lower the coefficient of `w`
  obtain ⟨V, eV⟩ : ∃ V : ℝ → ℝ³, V = fun ε => vec x ![-t, 1 + lam * t, α * t - ε] := ⟨_, rfl⟩
  have V0 : ∀ i, ⟪x i - x 0, V 0⟫ = H t i := fun i => by rw [eH, eV]; simp only [sub_zero, ← eq]
  have cV : ∀ i, Continuous fun ε => ⟪x i - x 0, V ε⟫ := fun i => by
    rw [eV]; simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop
  have ev : ∀ {h : ℝ → ℝ}, Continuous h → 0 < h 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h ε := fun c h => ev0 c h
  have sg : ∀ {h : ℝ → ℝ}, Continuous h → h 0 ≠ 0 → (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h ε) ∨ (∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε < 0) := fun {h} c n => by
    rcases lt_or_gt_of_ne n with k | k
    · exact Or.inr ((ev0 c.neg (neg_pos.2 k)).mono fun _ h => neg_pos.1 h)
    · exact Or.inl (ev0 c k)
  have q136 := sg (h := fun ε => -(1 + lam * t) + d 2 * (1 - ε)) (by fun_prop) (by
    rw [show -(1 + lam * t) + d 2 * (1 - 0) = (d 2 - 1) + -lam * t by ring]; exact w2)
  have q124 := sg (h := fun ε => ε - α * t + d 3 * (1 - ε)) (by fun_prop) (by
    rw [show (0 : ℝ) - α * t + d 3 * (1 - 0) = d 3 + -α * t by ring]; exact w3)
  have q4 : (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪x 1 - x 0, V ε⟫ - ⟪x 4 - x 0, V ε⟫) ∨ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪x 2 - x 0, V ε⟫ - ⟪x 4 - x 0, V ε⟫ := by
    rcases g4 with h | h
    · exact Or.inl (ev ((cV 1).sub (cV 4)) (by simp only [V0]; linarith))
    · exact Or.inr (ev ((cV 2).sub (cV 4)) (by simp only [V0]; linarith))
  have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 ∧ 0 < ⟪x 6 - x 0, V ε⟫ ∧ 0 < ⟪x 3 - x 0, V ε⟫ ∧ 0 < ⟪x 3 - x 0, V ε⟫ - ⟪x 1 - x 0, V ε⟫ ∧
      0 < ⟪x 6 - x 0, V ε⟫ - ⟪x 1 - x 0, V ε⟫ ∧ 0 < -⟪x 2 - x 0, V ε⟫ ∧
      0 < -(d 2 * (ε - α * t) + b 2 3 * -(1 + lam * t)) ∧ 0 < -(d 3 * t + b 3 1 * (ε - α * t)) ∧ 0 < -(d 3 * -(1 + lam * t) + b 3 2 * (ε - α * t)) := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    refine ((ev (h := fun ε => 1 - ε) (by fun_prop) (by simp)).mono fun _ h => sub_pos.1 h).and ?_
    refine (ev (cV 6) (by rw [V0]; exact g6)).and ((ev (cV 3) (by rw [V0]; exact g3)).and ?_)
    refine (ev ((cV 3).sub (cV 1)) (by simp only [Pi.sub_apply, V0]; linarith)).and ((ev ((cV 6).sub (cV 1)) (by simp only [Pi.sub_apply, V0]; linarith)).and ?_)
    refine (ev (cV 2).neg (by simp only [Pi.neg_apply, V0]; linarith)).and ?_
    have p1 : 0 < 1 + lam * t := by have := mul_pos lam0 t0; linarith
    refine (ev (h := fun ε => -(d 2 * (ε - α * t) + b 2 3 * -(1 + lam * t))) (by fun_prop) ?_).and
      ((ev (h := fun ε => -(d 3 * t + b 3 1 * (ε - α * t))) (by fun_prop) ?_).and (ev (h := fun ε => -(d 3 * -(1 + lam * t) + b 3 2 * (ε - α * t))) (by fun_prop) ?_))
    · have := mul_pos d2 (mul_pos α0 t0)
      have := mul_pos B23 p1
      linarith
    · have c31 : d 3 < b 3 1 * α := by
        have k : d 3 * d 1 < b 3 1 * α * d 1 := by
          have e : b 3 1 * α * d 1 = b 1 3 * b 3 1 := by rw [← αd]; ring
          have := F.T.ik; linarith
        exact lt_of_mul_lt_mul_right k P.le
      have := mul_lt_mul_of_pos_right c31 t0
      linarith
    · have := mul_pos d3 p1
      have := mul_pos B32 (mul_pos α0 t0)
      linarith
  have pick : ∀ {P Q : ℝ → Prop}, (∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) ∨ (∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε ∨ Q ε := fun h =>
    h.elim (fun h => h.mono fun _ => Or.inl) fun h => h.mono fun _ => Or.inr
  obtain ⟨ε, ⟨e0, e1, k6, k3, k13, k16, k2, h16, h24, h14⟩, r136, r124, r4⟩ := (near.and ((pick q136).and ((pick q124).and (pick q4)))).exists
  have e0' : 0 < ε := e0
  obtain ⟨ce, cf, cg⟩ := coords F ![-t, 1 + lam * t, α * t - ε]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ce cf cg
  obtain ⟨U, eU⟩ : ∃ U, U = V ε := ⟨_, rfl⟩
  have eU' : U = vec x ![-t, 1 + lam * t, α * t - ε] := by rw [eU, eV]
  rw [← eU'] at ce cf cg
  rw [← eU] at k6 k3 k13 k16 k2 r4
  have ce' : ⟪e, U⟫ = -t := ce
  have cf' : ⟪f, U⟫ = -(-(1 + lam * t)) := by rw [cf, neg_neg]
  have cg' : ⟪g, U⟫ = -(ε - α * t) := by rw [cg]; ring
  have K := faces_at (u := U) hS F ce' cf' cg'
  have U0 : U ≠ 0 := fun h => by
    rw [h, inner_zero_right] at ce; linarith
  have sum : t + -(1 + lam * t) + (ε - α * t) = ε - 1 := by rw [el]; ring
  have ed : d 1 * lam = d 1 - b 1 3 := by rw [el, ← αd]; ring
  have edt : d 1 * lam * t = (d 1 - b 1 3) * t := by rw [ed]
  have s36 : Front x {0, 3, 6} U ∨ Back x {0, 3, 6} U := by
    have e : d 2 * t + b 2 1 * -(1 + lam * t) = -(b 2 1) + (d 2 - b 2 1 * lam) * t := by ring
    rcases lt_or_gt_of_ne w1 with k | k
    · exact Or.inr (K.n036 (e ▸ k))
    · exact Or.inl (p036 hS F ce' cf' (e ▸ k))
  have h0 : ⟪x 0 - x 0, U⟫ = 0 := by simp
  have low : ∀ {i j : Fin 7}, ⟪x i - x 0, U⟫ < ⟪x j - x 0, U⟫ → ⟪x i, U⟫ < ⟪x j, U⟫ := fun h => inner_lt h
  refine hN (outlines (u := U) U0 (K.f123 (by rw [sum]; linarith)) (K.p035 (by linarith)) (K.p025 ?_) (K.n016 ?_) (K.n024 ?_) (K.n014 ?_) s36
    ?_ ?_ (low (by rw [h0]; linarith)) (low (by rw [h0]; exact k6)) (low (by rw [h0]; exact k3)) (low (sub_pos.1 k13)) (low (sub_pos.1 k16)) ?_)
  · have e : d 1 * (ε - α * t) + b 1 3 * t = d 1 * ε := by rw [← αd]; ring
    rw [e]; exact mul_pos P e0'
  · linarith
  · linarith
  · linarith
  · refine r136.imp (fun h => K.p136 ?_) (fun h => K.n136 ?_) <;> rw [sum] <;> linarith
  · refine r124.imp (fun h => K.p124 ?_) (fun h => K.n124 ?_) <;> rw [sum] <;> linarith
  · exact r4.imp (fun h => low (sub_pos.1 h)) fun h => low (sub_pos.1 h)

theorem _root_.MinimalityExtra.tricappedWithOneDeterminantLocally : MinimalityExtra.TricappedWithOneDeterminantLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h2 u1 c13 c23 n top side m M s det
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers F.T.rot.swap c2
  by_contra hN
  exact Minimality.OneDeterminant.frame hS F ⟨h2, u1, c13, c23, n, top, side⟩ hN det

end Minimality.OneDeterminant
