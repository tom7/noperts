module

public import MinimalityExtra.ContactMirror

/-!
# Three edges at a vertex and three more vertices

Proofs of `PermutedTripodCopyInAQuadrilateralIsRupert`, `TripodWithPointsInATriangleIsRupert` and `TripodWithOneCommonCoordinateIsRupert`.

The solids have the vertices `0`, `p 0`, `p 1`, `p 2` and, in the basis `p 0`, `p 1`, `p 2`, three more vertices with the coordinates `q 0`, `q 1`, `q 2`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra

namespace TripodEqualEdges

open ContactPassage ContactMirror

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

variable {V : Finset ℝ³}

theorem sum_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ n, f n = f i + f j + f k := by
  have hu : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k; decide
  rw [hu, sum_insert (by simp [hij, hik]), sum_pair hjk, add_assoc]

theorem det3_perm {p : Fin 3 → ℝ³} (hli : LinearIndependent ℝ p) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det3 (p i) (p j) (p k) ≠ 0 := by
  refine det3_ne_zero ?_
  have hinj : Function.Injective ![i, j, k] := by
    revert i j k; decide
  convert hli.comp _ hinj using 1
  ext n; fin_cases n <;> rfl

theorem under_tetrahedron {e₁ e₂ e₃ w y : ℝ³} (h0 : (0 : ℝ³) ∈ V) (h1 : e₁ ∈ V) (h2 : e₂ ∈ V) (h3 : e₃ ∈ V) (hdet : det3 e₁ e₂ e₃ ≠ 0)
    {c₁ c₂ c₃ t : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hc3 : 0 < c₃) (hs : c₁ + c₂ + c₃ < 1) (hy : y + t • w = c₁ • e₁ + c₂ • e₂ + c₃ • e₃) :
    Under V w y := by
  obtain ⟨z, hz⟩ := interior_nonempty h0 h1 h2 h3 (by simpa using hdet)
  obtain ⟨z1, z2, z3, hz'⟩ := exists_coord hdet z
  refine under_of_combo (k := ![0, e₁, e₂, e₃]) (c := ![1 - c₁ - c₂ - c₃, c₁, c₂, c₃]) (a := ![1 - z1 - z2 - z3, z1, z2, z3])
    (r := 0) (s := t) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ h0, subset_convexHull ℝ _ h1, subset_convexHull ℝ _ h2, subset_convexHull ℝ _ h3]
  · intro i; fin_cases i
    · change 0 < 1 - c₁ - c₂ - c₃
      linarith
    exacts [hc1, hc2, hc3]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hz']; module
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hy]; module

/-- A point is strictly inside the shadow, if on the screen it is strictly inside the triangle. -/
theorem under_triangle {P Q R y : ℝ³} (h0 : (0 : ℝ³) ∈ V) (hP : P ∈ V) (hQ : Q ∈ V) (hR : R ∈ V) (hdet : det3 P Q R ≠ 0)
    {b₁ b₂ e u v : ℝ} (hy : y = e • P + u • Q + v • R) (hU : 0 < u - b₁ * e) (hV : 0 < v - b₂ * e) (hUV : u - b₁ * e + (v - b₂ * e) < 1) :
    Under V (P + b₁ • Q + b₂ • R) y := by
  have T : ∀ a b : ℝ, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < a + d * b := fun a b ha => by
    have : ContinuousAt (fun d : ℝ => a + d * b) 0 := by fun_prop
    exact (this.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, ⟨⟨d1, d2⟩, d3⟩, d0⟩ := ((((T _ b₁ hU).and (T _ b₂ hV)).and (T _ (-(1 + b₁ + b₂)) (show
    0 < 1 - (u - b₁ * e + (v - b₂ * e)) by linarith))).and self_mem_nhdsWithin).exists
  refine under_tetrahedron h0 hP hQ hR hdet (t := d - e) (c₁ := d) (c₂ := u - b₁ * e + d * b₁) (c₃ := v - b₂ * e + d * b₂)
    d0 d1 d2 (by linarith) ?_
  rw [hy]; module

/-- A point is strictly inside the shadow, if on the screen it is strictly inside the quadrilateral `0`, `Q`, `A`, `R`. -/
theorem under_quadrilateral {P Q R A y : ℝ³} (h0 : (0 : ℝ³) ∈ V) (hQ : Q ∈ V) (hR : R ∈ V) (hA : A ∈ V) (hdet : det3 P Q R ≠ 0)
    {b₁ b₂ e u v ai aj ak : ℝ} (hAe : A = ai • P + aj • Q + ak • R) (hai : ai ≠ 0) (hy : y = e • P + u • Q + v • R)
    (hU : 0 < u - b₁ * e) (hV : 0 < v - b₂ * e) (hX : 0 < aj - b₁ * ai) (hY : 0 < ak - b₂ * ai) (hs : 1 < aj - b₁ * ai + (ak - b₂ * ai))
    (hf : (ak - b₂ * ai) * (u - b₁ * e - 1) + (1 - (aj - b₁ * ai)) * (v - b₂ * e) < 0)
    (hg : (aj - b₁ * ai) * (v - b₂ * e - 1) + (1 - (ak - b₂ * ai)) * (u - b₁ * e) < 0) :
    Under V (P + b₁ • Q + b₂ • R) y := by
  have hdet' : det3 Q R A ≠ 0 := by
    rw [hAe, show det3 Q R (ai • P + aj • Q + ak • R) = ai * det3 P Q R by coords]
    exact mul_ne_zero hai hdet
  obtain ⟨U, hUd⟩ : ∃ U, U = u - b₁ * e := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = v - b₂ * e := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = aj - b₁ * ai := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = ak - b₂ * ai := ⟨_, rfl⟩
  rw [← hUd, ← hWd, ← hXd, ← hYd] at hf hg
  rw [← hXd, ← hYd] at hs
  rw [← hUd] at hU
  rw [← hWd] at hV
  rw [← hXd] at hX
  rw [← hYd] at hY
  have hs' : 0 < X + Y - 1 := by linarith
  have h1 : max 0 ((U + W - 1) / (X + Y - 1)) < min (U / X) (W / Y) := by
    refine max_lt (lt_min (div_pos hU hX) (div_pos hV hY)) (lt_min ?_ ?_)
    · rw [div_lt_div_iff₀ hs' hX]; linear_combination hg
    · rw [div_lt_div_iff₀ hs' hY]; linear_combination hf
  obtain ⟨m, m1, m2⟩ := exists_between h1
  have m0 : 0 < m := (le_max_left _ _).trans_lt m1
  have m3 : U + W - 1 < m * (X + Y - 1) := (div_lt_iff₀ hs').1 ((le_max_right _ _).trans_lt m1)
  have m4 : m * X < U := (lt_div_iff₀ hX).1 (m2.trans_le (min_le_left _ _))
  have m5 : m * Y < W := (lt_div_iff₀ hY).1 (m2.trans_le (min_le_right _ _))
  refine under_tetrahedron h0 hQ hR hA hdet' (t := m * ai - e) (c₁ := U - m * X) (c₂ := W - m * Y) (c₃ := m)
    (by linarith) (by linarith) m0 (by linear_combination m3) ?_
  rw [hy, hAe, hUd, hWd, hXd, hYd]; module

theorem eventually_neg {f₀ f₁ : ℝ} (h : f₀ < 0 ∨ f₀ = 0 ∧ f₁ < 0) : ∀ᶠ c in 𝓝[>] (0 : ℝ), f₀ + c * f₁ < 0 := by
  rcases h with h | ⟨h0, h1⟩
  · have : ContinuousAt (fun c : ℝ => f₀ + c * f₁) 0 := by fun_prop
    exact (this.eventually (gt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc
    rw [h0, zero_add]
    exact mul_neg_of_pos_of_neg hc h1

theorem eventually_pos {f₀ f₁ : ℝ} (h : 0 < f₀) : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < f₀ + c * f₁ := by
  have : ContinuousAt (fun c : ℝ => f₀ + c * f₁) 0 := by fun_prop
  exact (this.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds

theorem mem_solid (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) :
    (0 : ℝ³) ∈ tripodSolid p q ∧ (∀ l, p l ∈ tripodSolid p q) ∧ ∀ l, ∑ n, q l n • p n ∈ tripodSolid p q := by
  refine ⟨by simp [tripodSolid], fun l => ?_, fun l => ?_⟩
  · fin_cases l <;> simp [tripodSolid]
  · fin_cases l <;> simp [tripodSolid, Fin.sum_univ_three]

theorem forall_solid {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {P : ℝ³ → Prop} (h0 : P 0) (hp : ∀ l, P (p l))
    (hA : ∀ l, P (∑ n, q l n • p n)) : ∀ x ∈ tripodSolid p q, P x := by
  intro x hx
  simp only [tripodSolid, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Fin.sum_univ_three] at hA
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h0, hp 0, hp 1, hp 2, hA 0, hA 1, hA 2]

/-- The isometry that permutes the three edges. -/
theorem exists_isometry {p : Fin 3 → ℝ³} (hli : LinearIndependent ℝ p) (σ : Equiv.Perm (Fin 3)) (h : ∀ l n, ⟪p (σ l), p (σ n)⟫ = ⟪p l, p n⟫) :
    ∃ g : ℝ³ →ₗ[ℝ] ℝ³, Isometry g ∧ ∀ l, g (p l) = p (σ l) := by
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ l, b l = p l := fun l => by simp [b]
  let g : ℝ³ →ₗ[ℝ] ℝ³ := b.constr ℝ fun l => p (σ l)
  have hg : ∀ l, g (p l) = p (σ l) := fun l => by rw [← hb]; exact b.constr_basis ℝ _ l
  have hi : (innerₗ ℝ³).compl₁₂ g g = innerₗ ℝ³ := by
    refine b.ext fun l => b.ext fun n => ?_
    simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, hb, hg, h]
  refine ⟨g, (g.isometryOfInner fun x y => ?_).isometry, hg⟩
  exact LinearMap.congr_fun₂ hi x y

theorem _root_.MinimalityExtra.permutedTripodCopyInAQuadrilateralIsRupert : PermutedTripodCopyInAQuadrilateralIsRupert := by
  intro p q τ i j k β γ hli hG hij hik hjk hβγ hai haj hak hs h
  obtain ⟨g, hg, hgp⟩ := exists_isometry hli τ.symm fun l n => by
    have := hG (τ.symm l) (τ.symm n)
    simpa using this.symm
  obtain ⟨m0, mp, mA⟩ := mem_solid p q
  have hdet := det3_perm hli hij hik hjk
  have hA : ∀ l, ∑ n, q l n • p n = q l i • p i + q l j • p j + q l k • p k := fun l => sum_three _ hij hik hjk
  have hgA : ∀ l, g (∑ n, q l n • p n) = q l (τ i) • p i + q l (τ j) • p j + q l (τ k) • p k := fun l => by
    have e : ∑ n, q l n • p (τ.symm n) = ∑ n, q l (τ n) • p n := by
      rw [← Equiv.sum_comp τ]; simp
    simp only [map_sum, map_smul, hgp, e]
    exact sum_three _ hij hik hjk
  have Ev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ l, Under (tripodSolid p q) (p i + (c * β) • p j + (c * γ) • p k) (g (∑ n, q l n • p n)) := by
    refine eventually_all.2 fun l => ?_
    obtain ⟨hu, hv, hf, hg'⟩ := h l
    have E1 := eventually_pos (f₁ := -(β * q l (τ i))) hu
    have E2 := eventually_pos (f₁ := -(γ * q l (τ i))) hv
    have E3 := eventually_pos (f₁ := -(β * q i i)) haj
    have E4 := eventually_pos (f₁ := -(γ * q i i)) hak
    have E5 := eventually_pos (f₁ := -(β * q i i + γ * q i i)) (show 0 < q i j + q i k - 1 by linarith)
    filter_upwards [E1, E2, E3, E4, E5, eventually_neg hf, eventually_neg hg'] with c e1 e2 e3 e4 e5 e6 e7
    refine under_quadrilateral m0 (mp j) (mp k) (mA i) hdet (hA i) hai (hgA l) (by linear_combination e1) (by linear_combination e2)
      (by linear_combination e3) (by linear_combination e4) (by linear_combination e5) (by linear_combination e6) (by linear_combination e7)
  have hV := interior_nonempty m0 (mp i) (mp j) (mp k) (by simpa using hdet)
  have hmem : ∀ l, l = i ∨ l = j ∨ l = k := by
    clear * - hij hik hjk; revert i j k; decide
  have hg0 : g 0 = 0 := map_zero g
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hβγ with ⟨hβ, hγ⟩ | ⟨hβ, hγ⟩
  · obtain ⟨c, e, c0⟩ := (Ev.and self_mem_nhdsWithin).exists
    have c0 : (0 : ℝ) < c := c0
    have h1 : 0 < c * β := mul_pos c0 hβ
    have h2 : 0 < c * γ := mul_pos c0 hγ
    have U0 : Under (tripodSolid p q) (p i + (c * β) • p j + (c * γ) • p k) 0 := by
      obtain ⟨d, d0, d1⟩ : ∃ d : ℝ, 0 < d ∧ d * (1 + c * β + c * γ) < 1 := by
        have hpos : 0 < 1 + c * β + c * γ := by linarith
        refine ⟨(1 + c * β + c * γ)⁻¹ / 2, half_pos (inv_pos.2 hpos), ?_⟩
        rw [div_mul_eq_mul_div, inv_mul_cancel₀ hpos.ne']; norm_num
      refine under_tetrahedron m0 (mp i) (mp j) (mp k) hdet (t := d) (c₁ := d) (c₂ := d * (c * β)) (c₃ := d * (c * γ))
        d0 (mul_pos d0 h1) (mul_pos d0 h2) (by linear_combination d1) (by module)
    have hn : cross (p j - p i) (p k - p i) ≠ 0 := fun h0 => hdet (by
      rw [show det3 (p i) (p j) (p k) = ⟪p i, cross (p j - p i) (p k - p i)⟫ by coords, h0, inner_zero_right])
    refine isRupert_of_triangle (w := p i + (c * β) • p j + (c * γ) • p k) hg (subset_convexHull ℝ _ (mp i))
      (subset_convexHull ℝ _ (mp j)) (subset_convexHull ℝ _ (mp k)) hV hn
      (forall_solid (.inr (by rw [hg0]; exact U0)) (fun l => .inl (subset_convexHull ℝ _ ?_)) fun l => .inr (e l))
    rw [hgp]
    rcases hmem (τ.symm l) with h | h | h <;> simp [h]
  · have E1 := eventually_pos (f₀ := 1) (f₁ := β + γ) one_pos
    obtain ⟨c, ⟨e, e1⟩, c0⟩ := ((Ev.and E1).and self_mem_nhdsWithin).exists
    have c0 : (0 : ℝ) < c := c0
    have h1 : c * β < 0 := mul_neg_of_pos_of_neg c0 hβ
    have h2 : c * γ < 0 := mul_neg_of_pos_of_neg c0 hγ
    have Ui : Under (tripodSolid p q) (p i + (c * β) • p j + (c * γ) • p k) (p i) :=
      under_triangle m0 (mp i) (mp j) (mp k) hdet (e := 1) (u := 0) (v := 0) (by module) (by linarith) (by linarith) (by linear_combination e1)
    have hn : cross (p j - 0) (p k - 0) ≠ 0 := fun h0 => hdet (by
      rw [show det3 (p i) (p j) (p k) = ⟪p i, cross (p j - 0) (p k - 0)⟫ by coords, h0, inner_zero_right])
    refine isRupert_of_triangle (w := p i + (c * β) • p j + (c * γ) • p k) hg (subset_convexHull ℝ _ m0)
      (subset_convexHull ℝ _ (mp j)) (subset_convexHull ℝ _ (mp k)) hV hn
      (forall_solid (.inl (subset_convexHull ℝ _ (by simp [hg0]))) (fun l => ?_) fun l => .inr (e l))
    rw [hgp]
    rcases hmem (τ.symm l) with h | h | h
    · rw [h]; exact .inr Ui
    · exact .inl (subset_convexHull ℝ _ (by simp [h]))
    · exact .inl (subset_convexHull ℝ _ (by simp [h]))

theorem _root_.MinimalityExtra.tripodWithPointsInATriangleIsRupert : TripodWithPointsInATriangleIsRupert := by
  intro p q i j k hli hij hik hjk h
  obtain ⟨m0, mp, mA⟩ := mem_solid p q
  have hdet := det3_perm hli hij hik hjk
  have Ev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ l, Under (tripodSolid p q) (p i + c • p j + c • p k) (∑ n, q l n • p n) := by
    refine eventually_all.2 fun l => ?_
    obtain ⟨hu, hv, hs⟩ := h l
    have E1 := eventually_pos (f₁ := -q l i) hu
    have E2 := eventually_pos (f₁ := -q l i) hv
    have E3 := eventually_neg (f₀ := q l j + q l k - 1) (f₁ := -(2 * q l i))
      (hs.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    filter_upwards [E1, E2, E3] with c e1 e2 e3
    exact under_triangle m0 (mp i) (mp j) (mp k) hdet (sum_three _ hij hik hjk) (by linear_combination e1) (by linear_combination e2)
      (by linear_combination e3)
  obtain ⟨c, e, c0⟩ := (Ev.and self_mem_nhdsWithin).exists
  have c0 : (0 : ℝ) < c := c0
  have U0 : Under (tripodSolid p q) (p i + c • p j + c • p k) 0 := by
    obtain ⟨d, d0, d1⟩ : ∃ d : ℝ, 0 < d ∧ d * (1 + c + c) < 1 := by
      have hpos : 0 < 1 + c + c := by linarith
      refine ⟨(1 + c + c)⁻¹ / 2, half_pos (inv_pos.2 hpos), ?_⟩
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hpos.ne']; norm_num
    refine under_tetrahedron m0 (mp i) (mp j) (mp k) hdet (t := d) (c₁ := d) (c₂ := d * c) (c₃ := d * c)
      d0 (mul_pos d0 c0) (mul_pos d0 c0) (by linear_combination d1) (by module)
  have hn : cross (p j - p i) (p k - p i) ≠ 0 := fun h0 => hdet (by
    rw [show det3 (p i) (p j) (p k) = ⟪p i, cross (p j - p i) (p k - p i)⟫ by coords, h0, inner_zero_right])
  have hmem : ∀ l, l = i ∨ l = j ∨ l = k := by
    clear * - hij hik hjk; revert i j k; decide
  refine isRupert_of_triangle (w := p i + c • p j + c • p k) (g := id) isometry_id (subset_convexHull ℝ _ (mp i))
    (subset_convexHull ℝ _ (mp j)) (subset_convexHull ℝ _ (mp k)) (interior_nonempty m0 (mp i) (mp j) (mp k) (by simpa using hdet)) hn
    (forall_solid (.inr U0) (fun l => .inl (subset_convexHull ℝ _ ?_)) fun l => .inr (e l))
  rcases hmem l with h | h | h <;> simp [h]

theorem _root_.MinimalityExtra.tripodWithOneCommonCoordinateIsRupert : TripodWithOneCommonCoordinateIsRupert := by
  intro p x z hli hn h01 h02 hx1 hz hcase
  have hx : 0 < x := (hz 0).1.trans_le (hz 0).2
  have others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  by_cases hx2 : x ≤ 1 / 2
  · refine tripodWithPointsInATriangleIsRupert p _ 0 1 2 hli (by decide) (by decide) (by decide) fun l => ?_
    have := hz l
    have := hz 1
    have := hz 2
    fin_cases l <;> simp [Fin.ext_iff] <;> grind
  have hx2 : 1 / 2 < x := lt_of_not_ge hx2
  obtain ⟨l₀, n₀, hne⟩ := hcase.resolve_left (not_le.2 hx2)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ z univ_nonempty
  obtain ⟨m, hm⟩ : ∃ m, z i < z m := by
    by_contra h
    push Not at h
    exact hne (le_antisymm ((h l₀).trans (hi n₀ (mem_univ _))) ((h n₀).trans (hi l₀ (mem_univ _))))
  obtain ⟨j, k, hij, hik, hjk⟩ := others i
  have him : i ≠ m := fun h => hm.ne (by rw [h])
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 3), τ = Equiv.swap i m := ⟨_, rfl⟩
  have τi : τ i = m := by rw [hτ, Equiv.swap_apply_left]
  have τj : τ j ≠ m := fun h => hij.symm (τ.injective (h.trans τi.symm))
  have τk : τ k ≠ m := fun h => hik.symm (τ.injective (h.trans τi.symm))
  have τjk : τ j ≠ τ k := fun h => hjk (τ.injective h)
  have hG : ∀ l n, ⟪p l, p n⟫ = if l = n then ‖p 0‖ ^ 2 else ⟪p 0, p 1⟫ := by
    intro l n
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq, hn]
    · have h12 : ⟪p 1, p 2⟫ = ⟪p 0, p 1⟫ := by rw [← h02, ← h01]
      have h02' : ⟪p 0, p 2⟫ = ⟪p 0, p 1⟫ := h01.symm
      fin_cases l <;> fin_cases n <;> first
        | exact absurd rfl h
        | exact rfl
        | exact h02'
        | exact h12
        | exact (real_inner_comm _ _).trans rfl
        | exact (real_inner_comm _ _).trans h02'
        | exact (real_inner_comm _ _).trans h12
  have hzi : z i < x := hm.trans_le (hz m).2
  refine permutedTripodCopyInAQuadrilateralIsRupert p _ τ i j k 1 1 hli (fun l n => by rw [hG (τ l) (τ n), hG l n]; simp only [τ.injective.eq_iff]) hij hik hjk (by norm_num)
    (by simpa using (hz i).1.ne') (by simpa [hij] using hx) (by simpa [hik] using hx) (by simp [hij, hik]; linarith) fun l => ?_
  simp only [ite_eq_right hij, ite_eq_right hik, ite_true, one_mul]
  by_cases hl : l = m
  · have lj : l ≠ τ j := by rw [hl]; exact τj.symm
    have lk : l ≠ τ k := by rw [hl]; exact τk.symm
    simp only [ite_eq_right lj, ite_eq_right lk, τi, ite_eq_left hl]
    refine ⟨hx, hx, .inr ⟨by ring, ?_⟩, .inr ⟨by ring, ?_⟩⟩ <;> rw [hl] <;> nlinarith
  have hl' : l = τ j ∨ l = τ k := by
    have key : ∀ a b c d : Fin 3, b ≠ a → c ≠ a → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
    exact key m _ _ l τj τk τjk hl
  have hzl := hz l
  rw [τi, ite_eq_right hl]
  have h1x : 0 ≤ 1 - x := by linarith
  have hzz : z i * z l < x * x := mul_lt_mul hzi hzl.2 hzl.1 hx.le
  rcases hl' with h | h
  · have lk : l ≠ τ k := by rw [h]; exact τjk
    simp only [ite_eq_left h, ite_eq_right lk]
    have tie : (1 - x) * (z l - x) = 0 → x * (x - 1) + (1 - x) * z l < 0 ∨ x * (x - 1) + (1 - x) * z l = 0 ∧
        z i * (1 - x) - x * (1 - x) + (z i * z l - x * x) < 0 :=
      fun h0 => .inr ⟨by linear_combination h0, by nlinarith [mul_nonneg h1x (sub_nonneg.2 hzi.le)]⟩
    refine ⟨hzl.1, hx, ?_⟩
    rcases hzl.2.lt_or_eq with hlt | heq
    · refine ⟨.inl (by nlinarith), ?_⟩
      rcases hx1.lt_or_eq with h1 | h1
      · exact .inl (by nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt)])
      · exact tie (by rw [h1]; ring)
    · refine ⟨.inr ⟨by rw [heq]; ring, by rw [heq]; nlinarith⟩, tie (by rw [heq]; ring)⟩
  · have lj : l ≠ τ j := by rw [h]; exact τjk.symm
    simp only [ite_eq_left h, ite_eq_right lj]
    have tie : (1 - x) * (z l - x) = 0 → x * (x - 1) + (1 - x) * z l < 0 ∨ x * (x - 1) + (1 - x) * z l = 0 ∧
        z i * z l - x * x + (z i * (1 - x) - x * (1 - x)) < 0 :=
      fun h0 => .inr ⟨by linear_combination h0, by nlinarith [mul_nonneg h1x (sub_nonneg.2 hzi.le)]⟩
    refine ⟨hx, hzl.1, ?_⟩
    rcases hzl.2.lt_or_eq with hlt | heq
    · refine ⟨?_, .inl (by nlinarith)⟩
      rcases hx1.lt_or_eq with h1 | h1
      · exact .inl (by nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt)])
      · exact tie (by rw [h1]; ring)
    · refine ⟨tie (by rw [heq]; ring), .inr ⟨by rw [heq]; ring, by rw [heq]; nlinarith⟩⟩

example : IsRupert (tripodSolid (fun i => EuclideanSpace.single i 1) fun l n => if l = n then ![1 / 4, 1 / 2, 1 / 2] l else 3 / 4) := by
  have hli : LinearIndependent ℝ fun i : Fin 3 => (EuclideanSpace.single i 1 : ℝ³) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    convert this using 1; ext i; simp
  refine tripodWithOneCommonCoordinateIsRupert _ _ _ hli (by simp) (by simp [EuclideanSpace.inner_single_left]) (by simp [EuclideanSpace.inner_single_left])
    (by norm_num) (fun l => by fin_cases l <;> norm_num) (.inr ⟨0, 1, by norm_num⟩)

/-- An example for the triangle: equal coordinates `x = 1/4`. -/
example : IsRupert (tripodSolid (fun i => EuclideanSpace.single i 1) fun l n => if l = n then 1 / 8 else 1 / 4) := by
  have hli : LinearIndependent ℝ fun i : Fin 3 => (EuclideanSpace.single i 1 : ℝ³) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    convert this using 1; ext i; simp
  refine tripodWithPointsInATriangleIsRupert _ _ 0 1 2 hli (by decide) (by decide) (by decide) fun l => ?_
  fin_cases l <;> norm_num [Fin.ext_iff]

end TripodEqualEdges

end MinimalityExtra
