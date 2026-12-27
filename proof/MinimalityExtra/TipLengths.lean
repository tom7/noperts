module

public import MinimalityExtra.RightAngledTipBounds
public import MinimalityExtra.EdgeOnSection
public import MinimalityExtra.FlatRupert

/-!
# Very different lengths at a right-angled tip

- `triangleHoldsBoxAroundShadowIsRupert`: a triangle in the solid that holds a rectangle around a shadow. The proof cuts the triangle to a trapezoid and uses `EdgeLongerThanShadowIsRupert`.
- `boxCornerWithAShortEdgeIsRupert`, `boxCornerWithALongEdgeIsRupert`: solids in a box that contain a corner of the box.
- `lengthsAtTheRightAngledTipOfANopert`: the type of the Septopert. All coordinates are between 0 and 1 (`all_coordinates`), so the solid is in a box.
- `viewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert`, `piercingNumbersAndLengthsAtARightAngledTip`: from `RightAngledTipBounds.two`.
- `twoShortTestsForRightAnglesAtTheTip`: two tests without the factor `1 - q i k`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipLengths

open TipPiercing

/-! ## The triangle -/

theorem square_sub (u v : ℝ³) (r : ℝ) : ⟪u - r • v, u - r • v⟫ = ⟪u, u⟫ - 2 * r * ⟪u, v⟫ + r ^ 2 * ⟪v, v⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
  ring

theorem _root_.MinimalityExtra.triangleHoldsBoxAroundShadowIsRupert : TriangleHoldsBoxAroundShadowIsRupert := by
  intro V e P Q T S a c he hi hP hQ hT h0 h1 hS hS2 hV h
  obtain ⟨N, hN⟩ : ∃ N, N = ‖Q - P‖ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ⟪T - P, Q - P⟫ := ⟨_, rfl⟩
  have hne : V.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; rintro rfl; simp at hi
  obtain ⟨o, ho, hmin⟩ := V.exists_min_image (fun v => ⟪e 1, v⟫) hne
  have c0 : 0 ≤ c := by simpa using (hV o ho o ho).1
  have a0 : 0 ≤ a := by simpa using (hV o ho o ho).2
  rw [← hN] at h hS2
  rw [← hg] at hS2 h0
  have n0 : 0 < N := lt_of_le_of_lt (by positivity) h
  have qq : ⟪Q - P, Q - P⟫ = N ^ 2 := by rw [real_inner_self_eq_norm_sq, hN]
  have tt : ⟪T - P, T - P⟫ = ‖T - P‖ ^ 2 := real_inner_self_eq_norm_sq _
  have g1 : g ≤ N ^ 2 := by
    have e1 : ⟪T - Q, P - Q⟫ = N ^ 2 - g := by
      rw [show T - Q = (T - P) - (Q - P) by abel, show P - Q = -(Q - P) by abel, inner_neg_right, inner_sub_left, qq, ← hg]; ring
    linarith
  -- the axes of the plane
  let f : Fin 2 → ℝ³ := ![N⁻¹ • (Q - P), (N / S) • (T - P - (g / N ^ 2) • (Q - P))]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    have k00 : ⟪N⁻¹ • (Q - P), N⁻¹ • (Q - P)⟫ = 1 := by
      rw [real_inner_smul_left, real_inner_smul_right, qq]; field_simp
    have k01 : ⟪N⁻¹ • (Q - P), (N / S) • (T - P - (g / N ^ 2) • (Q - P))⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right, qq, real_inner_comm, ← hg]; field_simp; ring
    have k11 : ⟪(N / S) • (T - P - (g / N ^ 2) • (Q - P)), (N / S) • (T - P - (g / N ^ 2) • (Q - P))⟫ = 1 := by
      rw [real_inner_smul_left, real_inner_smul_right, square_sub, qq, tt, ← hg]
      field_simp
      linear_combination -hS2
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [f] using k00
    · simpa [f] using k01
    · simpa [f] using (real_inner_comm _ _).trans k01
    · simpa [f] using k11
  -- the height of the trapezoid
  obtain ⟨H, hH⟩ : ∃ H, H = S / N := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; positivity
  have aH : a < H := by
    have k : a * N ^ 2 / S < N := by linarith
    rw [div_lt_iff₀ hS] at k
    rw [hH, lt_div_iff₀ n0]
    exact lt_of_mul_lt_mul_left (by linarith : N * (a * N) < N * S) n0.le
  obtain ⟨l, l0, l1, al⟩ : ∃ l, 0 < l ∧ l < 1 ∧ a < l * H := by
    refine ⟨(a / H + 1) / 2, by positivity, ?_, ?_⟩
    · have := (div_lt_one H0).2 aH; linarith
    · have : (a / H + 1) / 2 * H = (a + H) / 2 := by field_simp
      rw [this]; linarith
  have cv := convex_convexHull ℝ (V : Set ℝ³)
  have f0 : N • f 0 = Q - P := by simp only [f, Matrix.cons_val_zero]; rw [smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have f1 : (l * H) • f 1 = l • (T - P) - (l * (g / N ^ 2)) • (Q - P) := by
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [smul_smul, hH, show l * (S / N) * (N / S) = l by field_simp, smul_sub, smul_smul]
  have f0' : ∀ y : ℝ, y • f 0 = (y / N) • (Q - P) := fun y => by rw [← f0, smul_smul]; congr 1; field_simp
  refine edgeLongerThanShadowIsRupert V e f o P N (l * H) (l * (g / N)) (N - l * (N - g / N)) he hf hi hP ?_ ?_ ?_ ?_ ?_
  · rwa [f0, add_sub_cancel]
  · have := cv hP hT (sub_nonneg.2 l1.le) l0.le (sub_add_cancel 1 l)
    convert this using 1
    rw [f0', f1, show l * (g / N) / N = l * (g / N ^ 2) by field_simp]
    module
  · have := cv hQ hT (sub_nonneg.2 l1.le) l0.le (sub_add_cancel 1 l)
    convert this using 1
    rw [f0', f1, show (N - l * (N - g / N)) / N = 1 - l + l * (g / N ^ 2) by field_simp; ring]
    module
  · intro v hv
    refine ⟨?_, (hV o ho v hv).2.trans_lt al⟩
    rw [inner_sub_right]; exact sub_nonneg.2 (hmin v hv)
  · intro v hv w hw
    have k1 := (hV v hv w hw).1
    have k2 := (hV o ho v hv).2
    have k3 := (hV o ho w hw).2
    have s0 : 0 ≤ g / S := by positivity
    have s1 : 0 ≤ (N ^ 2 - g) / S := div_nonneg (by linarith) hS.le
    have u1 : l * (g / N) / (l * H) = g / S := by rw [hH]; field_simp
    have u2 : (N - (N - l * (N - g / N))) / (l * H) = (N ^ 2 - g) / S := by rw [hH]; field_simp; ring
    rw [u1, u2]
    have e1 : a * N ^ 2 / S = g / S * a + (N ^ 2 - g) / S * a := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left k2 s0, mul_le_mul_of_nonneg_left k3 s1]

/-! ## The corner of a box -/

section Corner

variable {V : Finset ℝ³} {e : Fin 3 → ℝ³} {L : Fin 3 → ℝ} {o : ℝ³}

theorem inner_ee (he : Orthonormal ℝ e) (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 he i j

/-- The hull of the corner and its three neighbors has inner points. -/
theorem solid_of_corner (he : Orthonormal ℝ e) (hL : ∀ l, 0 < L l) (ho : o ∈ convexHull ℝ (V : Set ℝ³)) (hc : ∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  by_contra h
  obtain ⟨u, hu, k⟩ := FlatRupert.exists_normal (fun i : Option (Fin 3) => i.elim o fun l => o + L l • e l) fun h' =>
    h (h'.mono (interior_mono (convexHull_min (by rintro _ ⟨i, rfl⟩; cases i with | none => exact ho | some l => exact hc l) (convex_convexHull ℝ _))))
  have k' : ∀ l, ⟪e l, u⟫ = 0 := fun l => by
    have := k (some l) none
    simp only [Option.elim, add_sub_cancel_left, real_inner_smul_right] at this
    rw [real_inner_comm]; exact (mul_eq_zero.1 this).resolve_left (hL l).ne'
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range e) := (he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let b := OrthonormalBasis.mk he hs
  have : u = 0 := by
    rw [← b.sum_repr u]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [b.repr_apply_apply, OrthonormalBasis.coe_mk, k', zero_smul]
  rw [this, norm_zero] at hu; norm_num at hu

/-- A point on an edge at the corner. -/
theorem on_edge (hL : ∀ l, 0 < L l) (ho : o ∈ convexHull ℝ (V : Set ℝ³)) (hc : ∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) {l : Fin 3} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ L l) :
    o + t • e l ∈ convexHull ℝ (V : Set ℝ³) := by
  have := (convex_convexHull ℝ (V : Set ℝ³)) ho (hc l) (sub_nonneg.2 ((div_le_one (hL l)).2 t1)) (div_nonneg t0 (hL l).le) (sub_add_cancel 1 (t / L l))
  convert this using 1
  have : t = t / L l * L l := (div_mul_cancel₀ _ (hL l).ne').symm
  rw [smul_add, smul_smul, ← this]; module

theorem width (hV : ∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) (l : Fin 3) {v w : ℝ³} (hv : v ∈ V) (hw : w ∈ V) : ⟪e l, w - v⟫ ≤ L l := by
  rw [show w - v = (w - o) - (v - o) by abel, inner_sub_right]; linarith [(hV v hv l).1, (hV w hw l).2]

theorem two_axes (he : Orthonormal ℝ e) {i k : Fin 3} (h : i ≠ k) : Orthonormal ℝ ![e k, e i] := by
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [inner_ee he, h, h.symm, he.1]

/-- The products in the triangle with corners on the three edges. -/
theorem triangle_products (he : Orthonormal ℝ e) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b c : ℝ) :
    ⟪(o + a • e i) - (o + b • e j), (o + c • e k) - (o + b • e j)⟫ = b ^ 2 ∧ ‖(o + c • e k) - (o + b • e j)‖ ^ 2 = b ^ 2 + c ^ 2 := by
  constructor
  · simp only [add_sub_add_left_eq_sub, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_ee he, ite_eq_right hij, ite_eq_right hik, ite_eq_right hjk, ite_true]; ring
  · rw [← real_inner_self_eq_norm_sq]
    simp only [add_sub_add_left_eq_sub, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_ee he, ite_eq_right hjk, ite_eq_right hjk.symm, ite_true]; ring

theorem short_aux (he : Orthonormal ℝ e) (hL : ∀ l, 0 < L l) (hV : ∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) (ho : o ∈ convexHull ℝ (V : Set ℝ³))
    (hc : ∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : L k ≤ L j) (h1 : L i < (√2 - 1) / 2 * L k) : IsRupert V := by
  have m0 := hL k
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  obtain ⟨p1, p2⟩ := triangle_products (o := o) he hij hjk hik 0 (L k) (L k)
  obtain ⟨-, p3⟩ := triangle_products (o := o) he hjk.symm hij.symm hik.symm 0 (L k) 0
  have q1 := (triangle_products (o := o) he hik hjk.symm hij 0 (L k) (L k)).1
  rw [zero_smul, add_zero] at p1 p3 q1
  have hn : ‖(o + L k • e k) - (o + L k • e j)‖ = √2 * L k := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), p2, mul_pow, r2]; ring
  refine triangleHoldsBoxAroundShadowIsRupert V ![e k, e i] (o + L k • e j) (o + L k • e k) o (L k ^ 2) (L i) (L k) (two_axes he hik) (solid_of_corner he hL ho hc) (on_edge hL ho hc m0.le h) (hc k) ho
    (by rw [p1]; positivity) (by rw [q1]; positivity) (by positivity) ?_ (fun v hv w hw => ⟨width hV k hv hw, width hV i hv hw⟩) ?_
  · have p3' : ‖o - (o + L k • e j)‖ ^ 2 = L k ^ 2 := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, he.1, mul_one, Real.norm_eq_abs, sq_abs]
    rw [p2, p1, p3']; ring
  · rw [p2, hn, show L i * (L k ^ 2 + L k ^ 2) / L k ^ 2 = 2 * L i by field_simp; ring]
    linarith

theorem long_aux (he : Orthonormal ℝ e) (hL : ∀ l, 0 < L l) (hV : ∀ v ∈ V, ∀ l, 0 ≤ ⟪e l, v - o⟫ ∧ ⟪e l, v - o⟫ ≤ L l) (ho : o ∈ convexHull ℝ (V : Set ℝ³))
    (hc : ∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : L k ≤ L j) (h1 : (2 + √2) * L j ≤ L i) : IsRupert V := by
  have m0 := hL k
  have M0 := hL j
  have i0 := hL i
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  obtain ⟨p1, p2⟩ := triangle_products (o := o) he hij hjk hik (L i) (L j) (L k)
  have p3 := (triangle_products (o := o) he hjk.symm hij.symm hik.symm (0 : ℝ) (L j) (L i)).2
  have q1 := (triangle_products (o := o) he hik hjk.symm hij (L i) (L k) (L j)).1
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(o + L k • e k) - (o + L j • e j)‖ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ norm_nonneg _
  rw [← hN] at p2
  have hNpos : 0 < N := by
    by_contra! k0
    have : N = 0 := le_antisymm k0 N0
    rw [this] at p2; nlinarith only [m0, p2]
  obtain ⟨S, S0, hS⟩ : ∃ S, 0 < S ∧ S ^ 2 = N ^ 2 * L i ^ 2 + L j ^ 2 * L k ^ 2 := ⟨√(N ^ 2 * L i ^ 2 + L j ^ 2 * L k ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have hS' : N * L i < S := by
    refine lt_of_pow_lt_pow_left₀ 2 S0.le ?_
    rw [hS, mul_pow]; linarith [show 0 < L j ^ 2 * L k ^ 2 by positivity]
  have hk : √2 * L k ≤ N := by
    refine le_of_sq_le_sq ?_ N0
    rw [mul_pow, r2, p2]; nlinarith only [h, m0]
  refine triangleHoldsBoxAroundShadowIsRupert V ![e k, e j] (o + L j • e j) (o + L k • e k) (o + L i • e i) S (L j) (L k) (two_axes he hjk) (solid_of_corner he hL ho hc) (hc j) (hc k) (hc i)
    (by rw [p1]; positivity) (by rw [q1]; positivity) S0 ?_ (fun v hv w hw => ⟨width hV k hv hw, width hV j hv hw⟩) ?_
  · rw [← hN, p1, p3, hS, p2]; ring
  · rw [← hN]
    have k1 : L j * N ^ 2 / S < (1 - √2 / 2) * N := by
      rw [div_lt_iff₀ S0]
      have t : 0 < 1 - √2 / 2 := by nlinarith only [r2, r0]
      have e1 : (1 - √2 / 2) * (2 + √2) = 1 := by linear_combination (-1 / 2) * r2
      have a1 := mul_le_mul_of_nonneg_left h1 (mul_pos t (pow_pos hNpos 2)).le
      have a2 := mul_lt_mul_of_pos_left hS' (mul_pos t hNpos)
      have a3 : (1 - √2 / 2) * N ^ 2 * ((2 + √2) * L j) = L j * N ^ 2 := by linear_combination N ^ 2 * L j * e1
      linarith
    have k2 : L k ≤ √2 / 2 * N := by
      have := mul_le_mul_of_nonneg_left hk r0.le
      have e2 : √2 * (√2 * L k) = 2 * L k := by linear_combination L k * r2
      linarith
    linarith

theorem others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ j ≠ k ∧ i ≠ k := by decide

theorem _root_.MinimalityExtra.boxCornerWithAShortEdgeIsRupert : BoxCornerWithAShortEdgeIsRupert := by
  intro V e L o he hL hV ho hc i h
  obtain ⟨j, k, hij, hjk, hik⟩ := others i
  rcases le_total (L k) (L j) with g | g
  · exact short_aux he hL hV ho hc hij hjk hik g (h k hik.symm)
  · exact short_aux he hL hV ho hc hik hjk.symm hij g (h j hij.symm)

theorem _root_.MinimalityExtra.boxCornerWithALongEdgeIsRupert : BoxCornerWithALongEdgeIsRupert := by
  intro V e L o he hL hV ho hc i h
  obtain ⟨j, k, hij, hjk, hik⟩ := others i
  rcases le_total (L k) (L j) with g | g
  · exact long_aux he hL hV ho hc hij hjk hik g (h j hij.symm)
  · exact long_aux he hL hV ho hc hik hjk.symm hij g (h k hik.symm)

end Corner

/-! ## The solid with a right-angled tip -/

section Tip

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- The coordinates of `x 3` are between 0 and 1. -/
theorem first_coordinates (H : Solid x q t f g) (P : Pos x g) : (0 < q 0 0 ∧ q 0 0 < 1) ∧ (0 < q 0 1 ∧ q 0 1 < 1) ∧ (0 < q 0 2 ∧ q 0 2 < 1) := by
  obtain ⟨a0, a1, a2⟩ := H.pos.1
  have k := (less H.g0 (i := 0) (j := 3) (by decide) (by decide)).trans_eq H.ng0
  rw [H.a0, TipPiercing.comb, H.ng0] at k
  exact ⟨⟨a0, by linarith [mul_pos a1 P.b01, mul_pos a2 P.b02]⟩, ⟨a1, H.lt_one' P⟩, a2, H.lt_one P⟩

/-- All nine coordinates are between 0 and 1. So the solid is in a box, or in an oblique box if the angles are arbitrary. -/
theorem all_coordinates (H : Solid x q t f g) (P : Pos x g) (i l : Fin 3) : 0 < q i l ∧ q i l < 1 := by
  obtain ⟨a, b, c⟩ := first_coordinates H P
  obtain ⟨a', b', c'⟩ := first_coordinates H.cycle P.cycle
  obtain ⟨a'', b'', c''⟩ := first_coordinates H.cycle.cycle P.cycle.cycle
  fin_cases i <;> fin_cases l
  exacts [a, b, c, c', a', b', b'', c'', a'']

theorem _root_.MinimalityExtra.lengthsAtTheRightAngledTipOfANopert : LengthsAtTheRightAngledTipOfANopert := by
  intro x L h hp hperp hL hN i j k hij hjk hik
  obtain ⟨q, hq⟩ := exists_coordinates (x := x) fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  have Q := all_coordinates H (H.positive hp)
  have L0 : ∀ l, 0 < L l := fun l => by
    rw [hL]
    refine norm_pos_iff.2 (sub_ne_zero.2 ?_)
    fin_cases l <;> exact H.injective.ne (by decide)
  obtain ⟨p, hP⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have pp : ∀ l m, ⟪p l, p m⟫ = if l = m then L l ^ 2 else 0 := fun l m => by
    split_ifs with c
    · rw [← c, real_inner_self_eq_norm_sq, hL, hP]
    · rw [hP]; exact hperp l m c
  have he : Orthonormal ℝ fun l => (L l)⁻¹ • p l := by
    rw [orthonormal_iff_ite]
    intro l m
    rw [real_inner_smul_left, real_inner_smul_right, pp]
    split_ifs with c
    · rw [← c]; have := L0 l; field_simp
    · simp
  have box : ∀ v ∈ Finset.univ.image x, ∀ l, 0 ≤ ⟪(L l)⁻¹ • p l, v - x 6⟫ ∧ ⟪(L l)⁻¹ • p l, v - x 6⟫ ≤ L l := by
    have key : ∀ (l : Fin 3) (w : ℝ³) (s : ℝ), 0 ≤ s → s ≤ 1 → ⟪p l, w⟫ = s * L l ^ 2 → 0 ≤ ⟪(L l)⁻¹ • p l, w⟫ ∧ ⟪(L l)⁻¹ • p l, w⟫ ≤ L l := fun l w s s0 s1 hw => by
      have e1 : ⟪(L l)⁻¹ • p l, w⟫ = s * L l := by rw [real_inner_smul_left, hw]; have := L0 l; field_simp
      rw [e1]
      exact ⟨mul_nonneg s0 (L0 l).le, by linarith [mul_le_mul_of_nonneg_right s1 (L0 l).le]⟩
    have near : ∀ l m, 0 ≤ ⟪(L l)⁻¹ • p l, p m⟫ ∧ ⟪(L l)⁻¹ • p l, p m⟫ ≤ L l := fun l m => by
      by_cases c : l = m
      · exact key l _ 1 zero_le_one le_rfl (by rw [pp, ite_eq_left c, one_mul])
      · exact key l _ 0 le_rfl zero_le_one (by rw [pp, ite_eq_right c, zero_mul])
    have far : ∀ l m, 0 ≤ ⟪(L l)⁻¹ • p l, ![x 3, x 4, x 5] m - x 6⟫ ∧ ⟪(L l)⁻¹ • p l, ![x 3, x 4, x 5] m - x 6⟫ ≤ L l := fun l m => by
      refine key l _ (q m l) (Q m l).1.le (Q m l).2.le ?_
      rw [hq m, inner_sum]
      have : ∀ n, ⟪p l, q m n • (![x 0, x 1, x 2] n - x 6)⟫ = if l = n then q m n * L l ^ 2 else 0 := fun n => by
        rw [real_inner_smul_right, show ![x 0, x 1, x 2] n - x 6 = p n by rw [hP], pp, mul_ite, mul_zero]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    intro v hv l
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hv
    fin_cases n
    · simpa [hP] using near l 0
    · simpa [hP] using near l 1
    · simpa [hP] using near l 2
    · exact far l 0
    · exact far l 1
    · exact far l 2
    · simpa using (L0 l).le
  have mem : ∀ n, x n ∈ convexHull ℝ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³) := fun n => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem x (Finset.mem_univ n)))
  have ends : ∀ l, x 6 + L l • (L l)⁻¹ • p l ∈ convexHull ℝ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³) := fun l => by
    rw [smul_smul, mul_inv_cancel₀ (L0 l).ne', one_smul, hP]
    simp only [add_sub_cancel]
    fin_cases l
    exacts [mem 0, mem 1, mem 2]
  have jk : ∀ m, m ≠ i → m = j ∨ m = k := by revert i j k; decide
  have s0 : 0 < (√2 - 1) / 2 := by
    have : 1 < √2 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  constructor
  · by_contra! c
    refine hN (boxCornerWithAShortEdgeIsRupert _ _ L (x 6) he L0 box (mem 6) ends i fun m hm => c.trans_le (mul_le_mul_of_nonneg_left ?_ s0.le))
    rcases jk m hm with rfl | rfl
    exacts [min_le_left _ _, min_le_right _ _]
  · by_contra! c
    refine hN (boxCornerWithALongEdgeIsRupert _ _ L (x 6) he L0 box (mem 6) ends i fun m hm => le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) c)
    rcases jk m hm with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]

/-! ## The piercing numbers -/

/-- The view for the order `1`, `2`, `0`. -/
theorem first_view (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    ⟪x 1 - x 6, (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) • (x 1 - x 6) + (q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 2 - x 6) +
      (1 - q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) - q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 0 - x 6)⟫ ≤
    ⟪x 0 - x 6, (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) • (x 1 - x 6) + (q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 2 - x 6) +
      (1 - q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) - q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 0 - x 6)⟫ := by
  obtain ⟨⟨-, R1, R2⟩, -⟩ := H.excess
  have := RightAngledTipBounds.two H P hN (div_mul_cancel₀ (q 1 1) R1.ne') (div_mul_cancel₀ (q 2 2) R2.ne')
  rw [RightAngledTipBounds.inner_comb, RightAngledTipBounds.inner_comb] at this
  rw [TipPiercing.comb, TipPiercing.comb]
  linarith

theorem _root_.MinimalityExtra.viewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert : ViewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert := by
  intro x q R c h hq hR hc hp hN i j k hij hjk hik u hu
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  subst hu
  have e1 : ∀ l, c l = q l l / (q l k + q l i + q l j - 1) := fun l => by
    rw [hc, hR, RightAngledTipBounds.sum_three _ hik.symm hij hjk.symm]
  rw [e1 i, e1 j]
  exact six (C := fun x q => ⟪x 1 - x 6, (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) • (x 1 - x 6) + (q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 2 - x 6) +
      (1 - q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) - q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 0 - x 6)⟫ ≤
    ⟪x 0 - x 6, (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) • (x 1 - x 6) + (q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 2 - x 6) +
      (1 - q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) - q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) • (x 0 - x 6)⟫) first_view H (H.positive hp) hN k i j hik.symm hij hjk.symm

theorem _root_.MinimalityExtra.piercingNumbersAndLengthsAtARightAngledTip : PiercingNumbersAndLengthsAtARightAngledTip := by
  intro x q R c W h hq hR hc hp hperp hW hN i j k hij hjk hik
  have key := fun j k (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => viewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert x q R c h hq hR hc hp hN i j k hij hjk hik _ rfl
  simp only [TipPiercing.comb, real_inner_self_eq_norm_sq, ← hW] at key
  have a := key j k hij hjk hik
  have b := key k j hik hjk.symm hij
  rw [hperp i j hij, hperp i k hik, hperp k i hik.symm, hperp k j hjk.symm] at a
  rw [hperp i j hij, hperp i k hik, hperp j i hij.symm, hperp j k hjk] at b
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  have ck : 0 < c k := by
    have := H.pos
    have R0 := H.excess.1
    rw [hc, hR, Fin.sum_univ_three]
    fin_cases k
    exacts [div_pos this.1.1 R0.1, div_pos this.2.1.2.1 R0.2.1, div_pos this.2.2.2.2 R0.2.2]
  have Wj : 0 < W j := by
    rw [hW]
    refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2
    fin_cases j <;> exact H.injective.ne (by decide)
  exact ⟨by linarith, by linarith [mul_pos Wj ck]⟩

/-! ## The short tests -/

/-- A short test implies the full one. -/
theorem full_of_short {A Ri Rj X Y C E M K G : ℝ} (hRi : 0 < Ri) (hX : 0 < X) (hKG : 0 ≤ K * G) (hC : 0 ≤ C) (h : Y * Ri ≤ X * Rj) (hA : K * G * (C * Rj + E * Ri) < M * Ri * A) :
    K * G * (C * Y + E * X) < M * X * A := by
  have a := mul_lt_mul_of_pos_left hA hX
  have b := mul_le_mul_of_nonneg_left h (mul_nonneg hKG hC)
  refine lt_of_mul_lt_mul_left ?_ hRi.le
  linarith

theorem of_short {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {R W : Fin 3 → ℝ}
    (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (hR : ∀ i, R i = ∑ j, q i j - 1)
    (hp : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫)
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {r : ℝ} (hr : (1 - q j k) * R i ≤ (1 - q i k) * R j) (T : ShortTest q R W i j k r) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  have Q := all_coordinates H (H.positive hp)
  have B : 1 ≤ q i i + q i j := six (C := fun _ q => 1 ≤ q 0 0 + q 0 1) (fun H P hN => H.coordinates P hN) H (H.positive hp) hN i j k hij hjk hik
  have Wp : ∀ l, 0 < W l := fun l => by
    rw [hW]
    refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2
    fin_cases l <;> exact H.injective.ne (by decide)
  have Rp : 0 < R i := by
    have R0 := H.excess.1
    rw [hR, Fin.sum_univ_three]
    fin_cases i
    exacts [R0.1, R0.2.1, R0.2.2]
  obtain ⟨r0, r1, hC, hE, h2, h3⟩ := T
  have w := Wp j
  have X0 : 0 < 1 - q i k := sub_pos.2 (Q i k).2
  have G0 : 0 < q j i + r * q j j := add_pos (Q j i).1 (mul_pos r0 (Q j j).1)
  have h3' := full_of_short Rp X0 (mul_nonneg (sub_nonneg.2 B) G0.le) ((mul_pos w X0).trans hC).le hr h3
  have eC : W j * (q i j - r * W i / W j * q i i) = W j * q i j - r * W i * q i i := by field_simp
  have eE : W j * (r * W i / W j * q j i - q j j) = r * W i * q j i - W j * q j j := by field_simp
  refine hN (sixTestsForRightAnglesAtTheTip x q h hq hp hperp i j k hij hjk hik W _ r _ _ hW r0 r1 rfl rfl rfl ?_ ?_ ?_ ?_)
  · exact lt_of_mul_lt_mul_left (by rw [eC]; exact hC) w.le
  · refine lt_of_mul_lt_mul_left (a := W j) ?_ w.le
    rw [eE]; refine lt_of_eq_of_lt ?_ hE; field_simp
  · rw [eE]; refine lt_of_eq_of_lt ?_ h2; ring
  · rw [eE]
    refine lt_of_eq_of_lt ?_ (h3'.trans_eq ?_)
    · linear_combination (q i i + q i j - 1) * (q j i + r * q j j) * ((1 - q j k) * eC + (1 - q i k) * eE)
    · ring

theorem _root_.MinimalityExtra.twoShortTestsForRightAnglesAtTheTip : TwoShortTestsForRightAnglesAtTheTip := by
  intro x q R W h hq hR hp hperp hW i j k hij hjk hik r s hr hs
  rcases le_total ((1 - q j k) * R i) ((1 - q i k) * R j) with c | c
  · exact of_short h hq hR hp hperp hW hij hjk hik c hr
  · exact of_short h hq hR hp hperp hW hij.symm hik hjk c hs

end Tip

end MinimalityExtra.TipLengths
