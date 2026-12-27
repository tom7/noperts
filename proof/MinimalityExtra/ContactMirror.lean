module

public import MinimalityExtra.ContactPassage
public import MinimalityExtra.EdgeShadow
public import Nopert

/-!
# Reflected copies that keep two or three vertices fixed

Two applications of `MinimalityExtra.ContactPassage`.

- `isRupert_of_chord`: a chord and two further vertices `t`, `a`. The copy is the reflection in the plane through `t`, `a` and the middle of the chord.
- `isRupert_of_moved_tip`, `isRupert_of_moved_vertex`: three edges `p 0`, `p 1`, `p 2` at the vertex `0`, and three more vertices, two of which are nearly mirror images. The copy is the reflection that swaps `p 0` and `p 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra.ContactMirror

open ContactPassage

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

variable {V : Finset ℝ³}

theorem interior_nonempty {a b c d : ℝ³} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (h : det3 (b - a) (c - a) (d - a) ≠ 0) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  refine (not_coplanar_iff_interior_convexHull_nonempty _).1 (Noperts.not_coplanar_of_det3_ne_zero ha hb hc hd fun h1 => h ?_)
  rw [← h1, Noperts.det3, Matrix.det_fin_three]
  simp [det3]; ring

theorem det3_ne_zero {a b c : ℝ³} (h : LinearIndependent ℝ ![a, b, c]) : det3 a b c ≠ 0 := by
  have := EdgeShadow.det3_ne_zero_of_linearIndependent h
  rwa [Minimality.det3_expand] at this

/-- Coordinates of a point in a basis. -/
theorem exists_coord {e f u : ℝ³} (h : det3 e f u ≠ 0) (z : ℝ³) : ∃ α β γ : ℝ, z = α • e + β • f + γ • u := by
  refine ⟨(det3 e f u)⁻¹ * det3 z f u, (det3 e f u)⁻¹ * det3 e z u, (det3 e f u)⁻¹ * det3 e f z, ?_⟩
  rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← ContactPassage.cramer, inv_smul_smul₀ h]

theorem tendsto_view (u v : ℝ³) : Tendsto (fun e : ℝ => u + e • v) (𝓝[>] 0) (𝓝 u) := by
  have : Tendsto (fun e : ℝ => u + e • v) (𝓝 0) (𝓝 (u + (0 : ℝ) • v)) := (by fun_prop : Continuous fun e : ℝ => u + e • v).tendsto 0
  rw [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-! ## A tip that moves in the plane through an edge -/

section Tip

variable {p₀ p₁ p₂ : ℝ³} {b c : ℝ}

theorem under_plane_aux (hdet : det3 p₀ p₁ p₂ ≠ 0) (h0 : (0 : ℝ³) ∈ V) (hp0 : p₀ ∈ V) (h1 : p₁ ∈ V) (h2 : p₂ ∈ V)
    (hD : c • p₀ + b • p₁ + b • p₂ ∈ V) (hb0 : 0 < b) (hb : b < 1) (r : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ b) (hlt : u < b) :
    Under V p₀ (r • p₀ + u • p₁ + v • p₂) := by
  obtain ⟨z, hz⟩ := interior_nonempty h0 hp0 h1 h2 (by simpa using hdet)
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hdet z
  have hσ : u / b + v - u < 1 := by
    have : u / b * b = u := div_mul_cancel₀ _ hb0.ne'
    have h3 : (u / b + v - u) * b < 1 * b := by nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 hv) hb0.le]
    exact lt_of_mul_lt_mul_right h3 hb0.le
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε, 0 < ε ∧ ε < u ∧ 2 * ε ≤ 1 - (u / b + v - u) := by
    refine ⟨min u (1 - (u / b + v - u)) / 2, half_pos (lt_min hu (by linarith)), ?_, ?_⟩
    · linarith [min_le_left u (1 - (u / b + v - u))]
    · linarith [min_le_right u (1 - (u / b + v - u))]
  have e3 : 0 < ε / b := div_pos e0 hb0
  have e4 : 0 < (u - ε) / b := div_pos (by linarith) hb0
  have e5 : (u - ε) / b = u / b - ε / b := sub_div _ _ _
  have e6 : (u - ε) / b * b = u - ε := div_mul_cancel₀ _ hb0.ne'
  refine under_of_combo (k := ![0, p₁, p₂, c • p₀ + b • p₁ + b • p₂]) (c := ![1 - ε - (v - u + ε) - (u - ε) / b, ε, v - u + ε, (u - ε) / b])
    (a := ![1 - z1 - z2, z1, z2, 0]) (r := -z0) (s := (u - ε) / b * c - r) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ h0, subset_convexHull ℝ _ h1, subset_convexHull ℝ _ h2, subset_convexHull ℝ _ hD]
  · intro i; fin_cases i
    · change 0 < 1 - ε - (v - u + ε) - (u - ε) / b
      linarith
    · exact e0
    · change 0 < v - u + ε
      linarith
    · exact e4
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hz']; module
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (norm := module) (-e6) • (p₁ + p₂)

/-- Seen along `p₀`, the point with the screen coordinates `(u, v)` is strictly inside the quadrilateral `(0, 0)`, `(1, 0)`, `(b, b)`, `(0, 1)`. -/
theorem under_plane (hdet : det3 p₀ p₁ p₂ ≠ 0) (h0 : (0 : ℝ³) ∈ V) (hp0 : p₀ ∈ V) (h1 : p₁ ∈ V) (h2 : p₂ ∈ V)
    (hD : c • p₀ + b • p₁ + b • p₂ ∈ V) (hb0 : 0 < b) (hb : b < 1) (r : ℝ) {u v : ℝ} (hu : 0 < u) (hub : u ≤ b) (hv : 0 < v) (hvb : v ≤ b)
    (hlt : u < b ∨ v < b) : Under V p₀ (r • p₀ + u • p₁ + v • p₂) := by
  rcases le_total u v with h | h
  · exact under_plane_aux hdet h0 hp0 h1 h2 hD hb0 hb r hu h hvb (hlt.elim id h.trans_lt)
  · rw [add_right_comm]
    refine under_plane_aux (c := c) (b := b) ?_ h0 hp0 h2 h1 (by rwa [add_right_comm]) hb0 hb r hv h hub (hlt.elim h.trans_lt id)
    rwa [show det3 p₀ p₂ p₁ = -det3 p₀ p₁ p₂ by coords, neg_ne_zero]

/-- The points of the diagonal between `0` and the outer corner are strictly inside. -/
theorem under_diagonal {w S y : ℝ³} {B s r k : ℝ} (hM : Under V w ((1 / 2 : ℝ) • S)) (h0 : (0 : ℝ³) ∈ V) (hD : B • S + k • w ∈ V)
    (hs : 0 < s) (hsB : s < B) (hy : y = s • S + r • w) : Under V w y := by
  refine Under.shift (r := -r) ?_
  have e : y + (-r) • w = s • S := by rw [hy]; module
  rw [e]
  rcases le_or_gt s (1 / 2) with h | h
  · have := hM.combo (subset_convexHull ℝ _ h0) (s := 2 * s) (by linarith) (by linarith)
    convert this using 1
    module
  · have hB : 0 < B - 1 / 2 := by linarith
    have h1 : 0 < (B - s) / (B - 1 / 2) := div_pos (by linarith) hB
    have h2 : (B - s) / (B - 1 / 2) * (B - 1 / 2) = B - s := div_mul_cancel₀ _ hB.ne'
    refine Under.shift (r := (1 - (B - s) / (B - 1 / 2)) * k) ?_
    have := hM.combo (subset_convexHull ℝ _ hD) h1 ((div_le_one hB).2 (by linarith))
    convert this using 1
    linear_combination (norm := module) h2 • S

/-- The copy `g V` has the contacts `0`, `p₁`, `p₂`. The view is close to `p₀`, and the outer corner on the diagonal is farther out than the inner one. -/
theorem isRupert_of_diagonal {g : ℝ³ → ℝ³} (hg : Isometry g) (hdet : det3 p₀ p₁ p₂ ≠ 0) (h0 : (0 : ℝ³) ∈ V) (hp0 : p₀ ∈ V) (h1 : p₁ ∈ V)
    (h2 : p₂ ∈ V) (hD : c • p₀ + b • p₁ + b • p₂ ∈ V) (hb0 : 1 / 2 < b) (hb : b < 1) (hc : 0 < c) {b' c' : ℝ} (hb' : 0 < b') (hc' : 0 < c')
    (hlt : b' < b ∨ b' = b ∧ c' < c)
    (h : ∀ x ∈ V, g x ∈ convexHull ℝ {0, p₁, p₂} ∨ g x = p₀ ∨ g x = c' • p₀ + b' • p₁ + b' • p₂ ∨
      ∃ r u v : ℝ, g x = r • p₀ + u • p₁ + v • p₂ ∧ 0 < u ∧ u ≤ b ∧ 0 < v ∧ v ≤ b ∧ (u < b ∨ v < b)) : IsRupert V := by
  have ht := tendsto_view p₀ (-(p₁ + p₂))
  have hbp : 0 < b := by linarith
  have H1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), Under V (p₀ + e • -(p₁ + p₂)) ((1 / 2 : ℝ) • (p₁ + p₂)) := by
    refine Under.eventually ?_ ht tendsto_const_nhds
    have := under_plane hdet h0 hp0 h1 h2 hD hbp hb 0 (u := 1 / 2) (v := 1 / 2) (by norm_num) hb0.le (by norm_num) hb0.le (.inl hb0)
    convert this using 1
    module
  have H2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), b' + e * c' < b + e * c := by
    rcases hlt with hlt | ⟨rfl, hlt⟩
    · have t1 : Tendsto (fun e : ℝ => b' + e * c') (𝓝 0) (𝓝 (b' + 0 * c')) := (by fun_prop : Continuous fun e : ℝ => b' + e * c').tendsto 0
      have t2 : Tendsto (fun e : ℝ => b + e * c) (𝓝 0) (𝓝 (b + 0 * c)) := (by fun_prop : Continuous fun e : ℝ => b + e * c).tendsto 0
      exact (t1.eventually_lt t2 (by simpa using hlt)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      have := mul_lt_mul_of_pos_left hlt (Set.mem_Ioi.1 he)
      linarith
  have H3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ V, g x ∈ convexHull ℝ {0, p₁, p₂} ∨ g x = p₀ ∨ g x = c' • p₀ + b' • p₁ + b' • p₂ ∨
      Under V (p₀ + e • -(p₁ + p₂)) (g x) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    rcases h x hx with h | h | h | ⟨r, u, v, h, u1, u2, v1, v2, h3⟩
    · exact .of_forall fun _ => .inl h
    · exact .of_forall fun _ => .inr (.inl h)
    · exact .of_forall fun _ => .inr (.inr (.inl h))
    · have := under_plane hdet h0 hp0 h1 h2 hD hbp hb r u1 u2 v1 v2 h3
      rw [← h] at this
      exact (this.eventually ht tendsto_const_nhds).mono fun _ h => .inr (.inr (.inr h))
  obtain ⟨e, ⟨⟨e1, e2⟩, e3⟩, e4, e5⟩ := (((H1.and H2).and H3).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hDe : (b + e * c) • (p₁ + p₂) + c • (p₀ + e • -(p₁ + p₂)) ∈ V := by
    convert hD using 1; module
  have hec := mul_pos e4 hc
  have hec' := mul_pos e4 hc'
  refine isRupert_of_triangle (w := p₀ + e • -(p₁ + p₂)) hg (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
    (interior_nonempty h0 hp0 h1 h2 (by simpa using hdet)) (fun h => hdet ?_) fun x hx => ?_
  · have e : det3 p₀ p₁ p₂ = ⟪p₀, cross (p₁ - 0) (p₂ - 0)⟫ := by coords
    rw [e, h, inner_zero_right]
  · rcases e3 x hx with h | h | h | h
    · exact .inl h
    · exact .inr (under_diagonal (s := e) (r := 1) e1 h0 hDe e4 (by linarith) (by rw [h]; module))
    · exact .inr (under_diagonal (s := b' + e * c') (r := c') e1 h0 hDe (by linarith) e2 (by rw [h]; module))
    · exact .inr h

theorem isRupert_of_moved_tip_aux [DecidableEq ℝ³] (hdet : det3 p₀ p₁ p₂ ≠ 0) (hn : ‖p₀‖ = ‖p₁‖) (hi : ⟪p₀, p₂⟫ = ⟪p₁, p₂⟫) {x z X Z y s : ℝ}
    (hX : 1 / 2 < X) (hX1 : X < 1) (hZ : 0 < Z) (hZX : Z < X) (hx : 0 < x) (hz : 0 < z) (hy : 0 < y) (hyX : y ≤ X) (hs : 0 < s) (hsX : s ≤ X)
    (hys : y < X ∨ s < X) (hlt : x < X ∨ x = X ∧ z < Z) :
    IsRupert {0, p₀, p₁, p₂, Z • p₀ + X • p₁ + X • p₂, x • p₀ + z • p₁ + x • p₂, y • p₀ + y • p₁ + s • p₂} := by
  let g := (ℝ ∙ (p₀ - p₁))ᗮ.reflection
  have g0 : g p₀ = p₁ := Submodule.reflection_sub hn
  have g1 : g p₁ = p₀ := by rw [← g0]; exact Submodule.reflection_reflection _ _
  have g2 : g p₂ = p₂ := Submodule.reflection_mem_subspace_eq_self (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hi, sub_self])
  refine isRupert_of_diagonal (V := {0, p₀, p₁, p₂, Z • p₀ + X • p₁ + X • p₂, x • p₀ + z • p₁ + x • p₂, y • p₀ + y • p₁ + s • p₂})
    (g := g) g.isometry hdet (by simp) (by simp) (by simp) (by simp) (b := X) (c := Z) (by simp) hX hX1 hZ (b' := x) (c' := z) hx hz hlt
    fun v hv => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (subset_convexHull ℝ _ (by simp))
  · exact .inl (subset_convexHull ℝ _ (by simp [g0]))
  · exact .inr (.inl g1)
  · exact .inl (subset_convexHull ℝ _ (by simp [g2]))
  · exact .inr (.inr (.inr ⟨X, Z, X, by simp only [map_add, map_smul, g0, g1, g2]; module, hZ, hZX.le, by linarith, le_rfl, .inl hZX⟩))
  · exact .inr (.inr (.inl (by simp only [map_add, map_smul, g0, g1, g2]; module)))
  · exact .inr (.inr (.inr ⟨y, y, s, by simp only [map_add, map_smul, g0, g1, g2]; module, hy, hyX, hs, hsX, hys⟩))

/-- The two vertices next to the mirror are `(Z, X, X)` and `(x, z, x)` in the basis `p₀`, `p₁`, `p₂`, and the reflection that swaps `p₀` and `p₁` does not swap them. The third
one `(y, y, s)` is on the mirror. All conditions are on the larger one of `x`, `X`. -/
theorem isRupert_of_moved_tip [DecidableEq ℝ³] (hli : LinearIndependent ℝ ![p₀, p₁, p₂]) (hn : ‖p₀‖ = ‖p₁‖) (hi : ⟪p₀, p₂⟫ = ⟪p₁, p₂⟫) {x z X Z y s : ℝ}
    (hx : 0 < x) (hX : 0 < X) (hz : 0 < z) (hZ : 0 < Z) (h1 : 1 / 2 < max x X) (h2 : max x X < 1) (hzm : z < max x X) (hZm : Z < max x X)
    (hy : 0 < y) (hym : y ≤ max x X) (hs : 0 < s) (hsm : s ≤ max x X) (hys : y < max x X ∨ s < max x X) (hne : (X, Z) ≠ (x, z)) :
    IsRupert {0, p₀, p₁, p₂, Z • p₀ + X • p₁ + X • p₂, x • p₀ + z • p₁ + x • p₂, y • p₀ + y • p₁ + s • p₂} := by
  have hdet := det3_ne_zero hli
  have cases : (x < X ∨ x = X ∧ z < Z) ∨ (X < x ∨ X = x ∧ Z < z) := by
    rcases lt_trichotomy x X with h | h | h
    · exact .inl (.inl h)
    · rcases lt_trichotomy z Z with h' | h' | h'
      · exact .inl (.inr ⟨h, h'⟩)
      · exact absurd (Prod.ext h.symm h'.symm) hne
      · exact .inr (.inr ⟨h.symm, h'⟩)
    · exact .inr (.inl h)
  rcases cases with h | h
  · rw [max_eq_right (h.elim le_of_lt fun h => h.1.le)] at *
    exact isRupert_of_moved_tip_aux hdet hn hi h1 h2 hZ hZm hx hz hy hym hs hsm hys h
  · rw [max_eq_left (h.elim le_of_lt fun h => h.1.le)] at *
    have := isRupert_of_moved_tip_aux (p₀ := p₁) (p₁ := p₀) (p₂ := p₂)
      (by rwa [show det3 p₁ p₀ p₂ = -det3 p₀ p₁ p₂ by coords, neg_ne_zero]) hn.symm hi.symm h1 h2 hz hzm hX hZ hy hym hs hsm hys h
    convert this using 1
    rw [add_comm (z • p₁), add_comm (X • p₁), add_comm (y • p₁)]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    clear * - hys h; tauto

/-- The case of the vertices `(Z, X, X)`, `(x, z, x)`, `(x, x, z)`. -/
theorem isRupert_of_moved_vertex [DecidableEq ℝ³] {p : Fin 3 → ℝ³} (hli : LinearIndependent ℝ p) (hn : ‖p 0‖ = ‖p 1‖) (hi : ⟪p 0, p 2⟫ = ⟪p 1, p 2⟫)
    {x z X Z : ℝ} (h1 : 1 / 2 < x) (h2 : x < 1) (hz : 0 < z) (hzx : z < x) (hZ : 0 < Z) (hZX : Z < X) (hX : X < 1) (hne : (X, Z) ≠ (x, z)) :
    IsRupert {0, p 0, p 1, p 2, Z • p 0 + X • p 1 + X • p 2, x • p 0 + z • p 1 + x • p 2, x • p 0 + x • p 1 + z • p 2} := by
  have hx : x ≤ max x X := le_max_left _ _
  have hX' : X ≤ max x X := le_max_right _ _
  have hli' : LinearIndependent ℝ ![p 0, p 1, p 2] := by
    convert hli using 1; ext i; fin_cases i <;> rfl
  exact isRupert_of_moved_tip hli' hn hi (by linarith) (by linarith) hz hZ (by linarith) (max_lt h2 hX) (by linarith) (by linarith) (by linarith) hx hz
    (by linarith) (.inr (by linarith)) hne

/-- An example with all hypotheses: the coordinate vectors, `(x, z) = (3/4, 1/4)` and `(X, Z) = (2/3, 1/3)`. -/
theorem example_moved_vertex [DecidableEq ℝ³] : IsRupert {(0 : ℝ³), EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
    !₂[1 / 3, 2 / 3, 2 / 3], !₂[3 / 4, 1 / 4, 3 / 4], !₂[3 / 4, 3 / 4, 1 / 4]} := by
  have hli : LinearIndependent ℝ fun i : Fin 3 => (EuclideanSpace.single i 1 : ℝ³) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    convert this using 1; ext i; simp
  have := isRupert_of_moved_vertex hli (by simp) (by simp [EuclideanSpace.inner_single_left]) (x := 3 / 4) (z := 1 / 4) (X := 2 / 3) (Z := 1 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert this using 1
  congr 5 <;> [skip; congr 1 <;> [skip; congr 1]] <;> (ext i; fin_cases i <;> simp)

end Tip

/-! ## A chord and two further vertices -/

section Chord

variable {M t a C : ℝ³} {r d : ℝ}

theorem interior_nonempty_chord (hdet : det3 C t a ≠ 0) (ht : M + t ∈ V) (ha : M + a ∈ V) (hC : M + C ∈ V) (hC' : M - C ∈ V) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  refine interior_nonempty hC' hC ht ha ?_
  have : det3 (M + C - (M - C)) (M + t - (M - C)) (M + a - (M - C)) = 2 * det3 C t a := by coords
  rw [this]; exact mul_ne_zero two_ne_zero hdet

/-- Seen along `r t + a`, the point with the coordinates `(l, j)` with respect to `t` and `C` is strictly inside the quadrilateral of `t`, `C`, `a`, `-C`. -/
theorem under_chord (hdet : det3 C t a ≠ 0) (hr : 0 < r) (ht : M + t ∈ V) (ha : M + a ∈ V) (hC : M + C ∈ V) (hC' : M - C ∈ V)
    {l j : ℝ} (m : ℝ) (h1 : -r * (1 - |j|) < l) (h2 : l < 1 - |j|) : Under V (r • t + a) (M + l • t + m • (r • t + a) + j • C) := by
  obtain ⟨z, hz⟩ := interior_nonempty_chord hdet ht ha hC hC'
  obtain ⟨α, β, γ, hz'⟩ := exists_coord (e := t) (f := C) (u := r • t + a) (by
    rwa [show det3 t C (r • t + a) = -det3 C t a by coords, neg_ne_zero]) (z - M)
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < 1 - |j| - l ∧ 2 * (δ * r) < l + r * (1 - |j|) := by
    have A : 0 < 1 - |j| - l := by linarith
    have B : 0 < l + r * (1 - |j|) := by linarith
    refine ⟨min ((1 - |j| - l) / 3) ((l + r * (1 - |j|)) / r / 3), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · linarith [min_le_left ((1 - |j| - l) / 3) ((l + r * (1 - |j|)) / r / 3)]
    · have h3 := mul_le_mul_of_nonneg_right (min_le_right ((1 - |j| - l) / 3) ((l + r * (1 - |j|)) / r / 3)) hr.le
      have h4 : (l + r * (1 - |j|)) / r / 3 * r = (l + r * (1 - |j|)) / 3 := by field_simp
      linarith
  have hr1 : 0 < 1 + r := by linarith
  have c1 : 0 < (l + r * (1 - |j| - 2 * δ)) / (1 + r) := div_pos (by linarith) hr1
  have c2 : 0 < ((1 - |j| - 2 * δ) - l) / (1 + r) := div_pos (by linarith) hr1
  have c3 : (l + r * (1 - |j| - 2 * δ)) / (1 + r) + ((1 - |j| - 2 * δ) - l) / (1 + r) = 1 - |j| - 2 * δ := by field_simp; ring
  have c4 : (l + r * (1 - |j| - 2 * δ)) / (1 + r) - r * (((1 - |j| - 2 * δ) - l) / (1 + r)) = l := by field_simp; ring
  have j1 := neg_abs_le j
  have j2 := le_abs_self j
  set ct := (l + r * (1 - |j| - 2 * δ)) / (1 + r)
  set ca := ((1 - |j| - 2 * δ) - l) / (1 + r)
  refine under_of_combo (k := ![M + t, M + a, M + C, M - C]) (c := ![ct, ca, (|j| + j) / 2 + δ, (|j| - j) / 2 + δ])
    (a := ![α, 0, (β + 1 - α) / 2, (1 - α - β) / 2]) (r := -γ) (s := ca - m) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ ht, subset_convexHull ℝ _ ha, subset_convexHull ℝ _ hC, subset_convexHull ℝ _ hC']
  · intro i; fin_cases i
    · exact c1
    · exact c2
    · change 0 < (|j| + j) / 2 + δ
      linarith
    · change 0 < (|j| - j) / 2 + δ
      linarith
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (norm := module) hz'
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (norm := module) (-c4) • t - c3 • M

/-- **A chord and two further vertices.** The chord has the ends `M + C`, `M - C`. The foot of `C` on the plane of `t` and `a` is `d (r t + a)`, with `0 < r`. -/
theorem isRupert_of_chord (hli : LinearIndependent ℝ ![C, t, a]) (hr : 0 < r) (hd : d ≠ 0) (hNt : ⟪C - d • (r • t + a), t⟫ = 0)
    (hNa : ⟪C - d • (r • t + a), a⟫ = 0) (ht : M + t ∈ V) (ha : M + a ∈ V) (hC : M + C ∈ V) (hC' : M - C ∈ V)
    (h : ∀ x ∈ V, x = M + t ∨ x = M + a ∨ x = M + C ∨ x = M - C ∨
      ∃ l m j : ℝ, x = M + l • t + m • (r • t + a) + j • C ∧ -r * (1 - |j|) < l ∧ l < 1 - |j|) : IsRupert V := by
  have hdet := det3_ne_zero hli
  set W := r • t + a with hW
  let R := (ℝ ∙ (C - d • W))ᗮ.reflection
  have Rt : R t = t := Submodule.reflection_mem_subspace_eq_self (by rwa [Submodule.mem_orthogonal_singleton_iff_inner_right])
  have Ra : R a = a := Submodule.reflection_mem_subspace_eq_self (by rwa [Submodule.mem_orthogonal_singleton_iff_inner_right])
  have RW : R W = W := by rw [hW, map_add, map_smul, Rt, Ra]
  have RC : R C = (2 * d) • W - C := by
    have h1 : R (C - d • W) = -(C - d • W) := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
    rw [map_sub, map_smul, RW] at h1
    linear_combination (norm := module) h1
  let g : ℝ³ → ℝ³ := fun x => M + R (x - M)
  have hg : Isometry g := (isometry_add_left M).comp (R.isometry.comp (IsometryEquiv.subRight M).isometry)
  have gt : g (M + t) = M + t := by simp only [g, add_sub_cancel_left, Rt]
  have ga : g (M + a) = M + a := by simp only [g, add_sub_cancel_left, Ra]
  have gC : g (M + C) = M + ((2 * d) • W - C) := by simp only [g, add_sub_cancel_left, RC]
  have gC' : g (M - C) = M - ((2 * d) • W - C) := by
    simp only [g]; rw [show M - C - M = -C by abel, map_neg, RC]; abel
  have hview := tendsto_view W (-(d • C))
  have H0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), Under V (W + e • -(d • C)) M := by
    refine Under.eventually ?_ hview tendsto_const_nhds
    have := under_chord hdet hr ht ha hC hC' (l := 0) (j := 0) 0 (by simpa using hr) (by simp)
    simpa using this
  have H1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), Under V (W + e • -(d • C)) (midpoint ℝ (M + t) (M + a)) := by
    refine Under.eventually ?_ hview tendsto_const_nhds
    have := under_chord hdet hr ht ha hC hC' (l := (1 - r) / 2) (j := 0) (1 / 2) (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith)
    convert this using 1
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have H2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ V, g x ∈ segment ℝ (M + t) (M + a) ∨ x = M + C ∨ x = M - C ∨ Under V (W + e • -(d • C)) (g x) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    rcases h x hx with h | h | h | h | ⟨l, m, j, h, h1, h2⟩
    · exact .of_forall fun _ => .inl (by rw [h, gt]; exact left_mem_segment ℝ _ _)
    · exact .of_forall fun _ => .inl (by rw [h, ga]; exact right_mem_segment ℝ _ _)
    · exact .of_forall fun _ => .inr (.inl h)
    · exact .of_forall fun _ => .inr (.inr (.inl h))
    · have := under_chord hdet hr ht ha hC hC' (l := l) (j := -j) (m + 2 * j * d) (by rwa [abs_neg]) (by rwa [abs_neg])
      have e : g x = M + l • t + (m + 2 * j * d) • W + (-j) • C := by
        simp only [g]
        rw [h, show M + l • t + m • W + j • C - M = l • t + m • W + j • C by abel, map_add, map_add, map_smul, map_smul, map_smul, Rt, RW, RC]
        module
      rw [← hW, ← e] at this
      exact (this.eventually hview tendsto_const_nhds).mono fun _ h => .inr (.inr (.inr h))
  have hdd : 0 < d ^ 2 := by positivity
  obtain ⟨e, ⟨⟨h0, h1⟩, h2⟩, e0, e1⟩ := (((H0.and H1).and H2).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * d ^ 2) by positivity))).exists
  have s0 : 0 < 2 * d ^ 2 * e := by positivity
  have s1 : 2 * d ^ 2 * e ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at e1; linarith
  refine isRupert_of_segment hg (subset_convexHull ℝ _ ht) (subset_convexHull ℝ _ ha) h1 fun x hx => ?_
  rcases h2 x hx with h | rfl | rfl | h
  · exact .inl h
  · refine .inr (Under.shift (r := -(2 * d)) ?_)
    have := h0.combo (subset_convexHull ℝ _ hC') s0 s1
    convert this using 1
    rw [gC]; module
  · refine .inr (Under.shift (r := 2 * d) ?_)
    have := h0.combo (subset_convexHull ℝ _ hC) s0 s1
    convert this using 1
    rw [gC']; module
  · exact .inr h

/-- An example with all hypotheses: `M = 0`, `t = (0, 1, 0)`, `a = (1, -1/2, 0)`, `C = (1, 0, 1)` with `r = 1/2`, `d = 1`, and one more vertex `(1, 0, 0)` with `(l, m, j) = (0, 1, 0)`. -/
theorem example_chord [DecidableEq ℝ³] : IsRupert {!₂[(0 : ℝ), 1, 0], !₂[(1 : ℝ), -1 / 2, 0], !₂[(1 : ℝ), 0, 1], -!₂[(1 : ℝ), 0, 1], !₂[(1 : ℝ), 0, 0]} := by
  have hW : (1 / 2 : ℝ) • !₂[(0 : ℝ), 1, 0] + !₂[(1 : ℝ), -1 / 2, 0] = !₂[(1 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> norm_num
  refine isRupert_of_chord (M := 0) (t := !₂[(0 : ℝ), 1, 0]) (a := !₂[(1 : ℝ), -1 / 2, 0]) (C := !₂[(1 : ℝ), 0, 1]) (r := 1 / 2) (d := 1) ?_ (by norm_num) one_ne_zero
    ?_ ?_ (by simp) (by simp) (by simp) (by simp) fun x hx => ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : ℝ³ => v 0) hg
    have h1 := congrArg (fun v : ℝ³ => v 1) hg
    have h2 := congrArg (fun v : ℝ³ => v 2) hg
    simp [Fin.sum_univ_three] at h0 h1 h2
    intro i; fin_cases i <;> simp <;> linarith
  · rw [hW]; simp [PiLp.inner_apply, Fin.sum_univ_three]
  · rw [hW]; simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp)
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (.inl (by simp)))
    · exact .inr (.inr (.inr (.inl (by simp))))
    · exact .inr (.inr (.inr (.inr ⟨0, 1, 0, by rw [hW]; simp, by norm_num, by norm_num⟩)))

end Chord

end MinimalityExtra.ContactMirror

end
