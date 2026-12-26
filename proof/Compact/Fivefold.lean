module

public import Compact.Icosahedral

@[expose] public section

/-!
# The reduction for solids with one fivefold axis

`not_isRupert_of_covered_charts` is for a group with three view charts, each with its own `Symmetry` (`Symmetry.ReducesCharts`). `c5_reduces` says that this holds for `Symmetry.c5` and every
group that contains the rotation by a fifth of a turn around the `z`-axis.

The quaternion of that rotation is `(1, 0, 0, τ)`, where `τ` is the tangent of 36 degrees. The largest trace gives `|u_z| ≤ (2 / φ - 1) / τ |q₀|`. The view can be replaced by its negative
and by its images under the five rotations. So it has `0 ≤ z`, and then the image with the largest `x` has `|y| ≤ τ x`.
-/

namespace Compact

open scoped Matrix

local notation "φ" => golden

/-! ### Several view charts -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ} {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {S : ℕ → Symmetry}

/-- The parts of the reduction that depend on the group, for three view charts. -/
structure Symmetry.ReducesCharts (S : ℕ → Symmetry) (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  group : IsFiniteGroup G
  /-- Each view has the form `(1, p, q)` in the domain of a view chart, up to a symmetry and a factor of any sign. -/
  view : ∀ n : Fin 3 → ℝ, n ≠ 0 → ∃ g ∈ G, ∃ (i : Fin 3) (c p q : ℝ), c ≠ 0 ∧ (S i).View p q ∧ c • ((g *ᵥ n) ∘ shift i) = ![1, p, q]
  /-- The views of a chart are in its root box. -/
  low : ∀ (i : Fin 3) (p q : ℝ), (S i).View p q → |p| ≤ 1 ∧ |q| ≤ 1
  /-- The rotation with the largest trace in its orbit is in the cell of each view chart. -/
  cell : ∀ {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}, 0 < n ⬝ᵥ n → IsMax G n R → ∀ {q₀ : ℝ} {u : Fin 3 → ℝ}, 0 < qsq q₀ u → qsq q₀ u • R = turnMat q₀ u →
    ∀ i : Fin 3, Cell (S i).rad (S i).walls (n ∘ shift i) q₀ (u ∘ shift i)

/-- **Each pose is equivalent to one in the domain of a view chart.** -/
theorem exists_pose_charts {r : ℝ → ℝ → Prop} (hS : Symmetry.ReducesCharts S G) (hV : Acts G V) (hr : Homogeneous r) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM r V n R) :
    ∃ (i : Fin 3) (p q : ℝ), (S i).View p q ∧ ∃ c < 4, ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
      Cell (S i).rad (S i).walls ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) ∧ Inside r (fun j => V j ∘ shift i) ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) := by
  have hG := hS.group
  -- the view is in the domain of a chart
  obtain ⟨g, hg, i, l, p, q, hl, hd, hv⟩ := hS.view n hn
  have hn2 : 0 < (g *ᵥ n) ⬝ᵥ (g *ᵥ n) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
    rw [dotProduct_self_eq_zero.mp h0.symm] at hv
    simpa using congrFun hv 0
  -- the rotation is in the cell
  obtain ⟨k, hk, hmax⟩ := exists_act_max hG hn2.ne' (g * R * gᵀ)
  have hR := act_mem hG hn2.ne' (conj_mem (hG.orth g hg) hR) hk
  obtain ⟨q₀, u, hpos, hQ⟩ := exists_quaternion _ hR
  have hcell := hS.cell hn2 hmax hpos hQ i
  -- the same with shifted coordinates
  have h1 := (((h.move hG hV hg).act hV hk).perm (shift i)).smul hl
  rw [hv] at h1
  rw [← qsq_shift q₀ u i] at hpos hQ
  have hQ : qsq q₀ (u ∘ shift i) • (act (g *ᵥ n) (g * R * gᵀ) k).submatrix (shift i) (shift i) = turnMat q₀ (u ∘ shift i) := by
    rw [turnMat_shift, ← hQ, Matrix.submatrix_smul]; rfl
  obtain ⟨c, hc, x, y, z, hx, hy, hz, ⟨m, e1, e2⟩, hpos, hQ⟩ := (inChart_four hpos).pose hpos hQ
  have hcell := hcell.scale l m
  rw [hv, e1, e2] at hcell
  exact ⟨i, p, q, hd, c, hc, x, y, z, hx, hy, hz, hcell, h1.inside hr hpos hQ⟩

theorem not_isRupert_of_covered_charts [Fintype J] [Nonempty J] (hS : Symmetry.ReducesCharts S G) (hV : Acts G V) {T : ℕ → List Region}
    (hT : ∀ i : Fin 3, ∀ R ∈ T i, RegionOK (fun j => V j ∘ shift i) R (S i)) (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => V j ∘ shift i) (S i) (T i) c root) :
    ¬ IsRupert (verts V) := by
  rintro ⟨I, hI, o, O, hO, h⟩
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  obtain ⟨i, p, q, hd, c, hc, x, y, z, hx, hy, hz, hcell, hpass⟩ := exists_pose_charts hS hV homogeneous_lt (view_ne_zero hO) (relative_mem hI hO) (insideM_of_rupert h2 h)
  obtain ⟨hp, hq⟩ := hS.low i p q hd
  rcases H i c hc p q x y z (inBox_root hp hq hx hy hz) ⟨hd, hcell⟩ (Passage.fits hpass) with h0 | ⟨h1, R, hR, hin⟩
  · rw [h0] at hpass; exact not_passage_identity _ _ hpass
  · rw [h1] at hcell hpass; exact (hT i R hR p q _ hd hcell hin).not_passage hpass

end

/-! ### A fifth of a turn around the `z`-axis -/

/-- The tangent of 36 degrees. -/
noncomputable def tan36 : ℝ := √(7 - 4 * φ)

local notation "τ" => tan36

theorem tan36_sq : τ ^ 2 = 7 - 4 * φ := Real.sq_sqrt (by linarith [golden_upper])

theorem tan36_pos : 0 < τ := Real.sqrt_pos.mpr (by linarith [golden_upper])

theorem tan36_upper : 11 * τ ≤ 8 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, tan36_sq]; linarith [golden_lower]

/-- The rotation by a fifth of a turn around the `z`-axis. -/
noncomputable def axisTurn : Matrix (Fin 3) (Fin 3) ℝ := (qsq 1 ![0, 0, τ])⁻¹ • turnMat 1 ![0, 0, τ]

theorem axisTurn_qsq : qsq 1 ![0, 0, τ] = 1 + τ ^ 2 := by simp [qsq, dotProduct, Fin.sum_univ_three]; ring

theorem axisTurn_pos : 0 < 1 + τ ^ 2 := by positivity

theorem axisTurn_mulVec (v : Fin 3 → ℝ) :
    axisTurn *ᵥ v = (1 + τ ^ 2)⁻¹ • ![(1 - τ ^ 2) * v 0 - 2 * τ * v 1, 2 * τ * v 0 + (1 - τ ^ 2) * v 1, (1 + τ ^ 2) * v 2] := by
  rw [axisTurn, axisTurn_qsq, Matrix.smul_mulVec]
  congr 1; funext i; fin_cases i <;> simp [turnMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem axisTurn_transpose_mulVec (v : Fin 3 → ℝ) :
    axisTurnᵀ *ᵥ v = (1 + τ ^ 2)⁻¹ • ![(1 - τ ^ 2) * v 0 + 2 * τ * v 1, -2 * τ * v 0 + (1 - τ ^ 2) * v 1, (1 + τ ^ 2) * v 2] := by
  rw [axisTurn, axisTurn_qsq, Matrix.transpose_smul, Matrix.smul_mulVec]
  congr 1; funext i; fin_cases i <;> simp [turnMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem axisTurn_orth : axisTurn * axisTurnᵀ = 1 := by
  have h := axisTurn_pos.ne'
  rw [axisTurn, axisTurn_qsq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, inv_smul_eq_iff₀ (mul_ne_zero h h)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

section
variable {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hG : IsFiniteGroup G) (hz : axisTurn ∈ G)
include hG hz

theorem c5_wall {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsMax G n R) {t : ℝ} {u : Fin 3 → ℝ} (hq : 0 < qsq t u) (hR : qsq t u • R = turnMat t u) :
    |40 * u 2| ≤ 13 * |t| := by
  have hm : Turns G 1 ![0, 0, τ] := ⟨by rw [axisTurn_qsq]; exact axisTurn_pos, hz⟩
  -- the length of the quaternion is `2 / φ`
  have e : qsq 1 ![0, 0, τ] = (2 * (φ - 1)) ^ 2 := by
    rw [axisTurn_qsq, tan36_sq]; linear_combination -4 * golden_sq
  have w := h.turn_abs hq hR hm.2 (hG.inv _ hm.2) hm.det (by linarith [golden_one_lt]) e (by rw [← e, smul_smul, mul_inv_cancel₀ hm.1.ne', one_smul])
  have w : |u 2| * τ ≤ (2 * φ - 3) * |t| := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, mul_zero, zero_add, abs_mul, abs_of_pos tan36_pos] at w
    exact w.trans_eq (by ring)
  -- the bound is a little larger than the true one
  have g : 19617 / 12124 ≤ φ := by nlinarith [golden_sq, golden_one_lt]
  have b : 40 * (2 * φ - 3) ≤ 13 * τ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) tan36_pos.le)
    rw [mul_pow, mul_pow 13, tan36_sq]
    linarith [golden_sq]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  refine le_of_mul_le_mul_right ?_ tan36_pos
  linarith [mul_le_mul_of_nonneg_right b (abs_nonneg t)]

/-- Each view has an image `m`, up to the sign, with `0 ≤ z` and `|y| ≤ τ x`. -/
theorem c5_view (n : Fin 3 → ℝ) : ∃ g ∈ G, ∃ s : ℝ, s ≠ 0 ∧ 0 ≤ (s • (g *ᵥ n)) 2 ∧ |(s • (g *ᵥ n)) 1| ≤ τ * (s • (g *ᵥ n)) 0 := by
  obtain ⟨s, hs, h0⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 ≤ s * n 2 := by
    rcases le_total 0 (n 2) with h | h
    · exact ⟨1, one_ne_zero, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  -- among the symmetries that don't change `z`, the one with the largest `x`
  obtain ⟨g, ⟨hg, hg2⟩, hmax⟩ := (hG.finite.subset (Set.sep_subset G fun g => ∀ v : Fin 3 → ℝ, (g *ᵥ v) 2 = v 2)).exists_maximalFor (fun g => (s • (g *ᵥ n)) 0) _
    ⟨1, hG.one, fun v => by rw [Matrix.one_mulVec]⟩
  have hpos := axisTurn_pos
  have hmax : ∀ k ∈ G, (∀ v : Fin 3 → ℝ, (k *ᵥ v) 2 = v 2) → (k *ᵥ (s • (g *ᵥ n))) 0 ≤ (s • (g *ᵥ n)) 0 := fun k hk hk2 => by
    have := (le_total _ _).elim id (hmax (j := k * g) ⟨hG.mul k hk g hg, fun v => by rw [← Matrix.mulVec_mulVec, hk2, hg2]⟩)
    beta_reduce at this
    rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at this
  have a := hmax _ hz fun v => by rw [axisTurn_mulVec]; simp [hpos.ne']
  have b := hmax _ (hG.inv _ hz) fun v => by rw [axisTurn_transpose_mulVec]; simp [hpos.ne']
  refine ⟨g, hg, s, hs, by rwa [Pi.smul_apply, hg2, smul_eq_mul], ?_⟩
  generalize s • (g *ᵥ n) = m at a b
  rw [axisTurn_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos] at a
  rw [axisTurn_transpose_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos] at b
  simp only [Matrix.cons_val_zero] at a b
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ (mul_pos two_pos tan36_pos) <;> linarith

end

/-- The view `(x, y, z)` is in the domain of a chart, if `x` is the largest coordinate. -/
theorem c5_view_mk {i : ℕ} {x y z : ℝ} (hx : 0 < x) (hy : |y| ≤ x) (hz : |z| ≤ x) (h : ∀ r ∈ (Symmetry.c5 i).rows, (0 : ℝ) ≤ r.1 * x + r.2.1 * y + r.2.2 * z) :
    (Symmetry.c5 i).View (y / x) (z / x) := by
  have b : ∀ {y : ℝ}, |y| ≤ x → |y / x| ≤ 1 := fun h => by rw [abs_div, abs_of_pos hx, div_le_one hx]; exact h
  have e : (((Symmetry.c5 i).low : ℤ) : ℝ) = -1 := by rw [show (Symmetry.c5 i).low = -1 from rfl, Int.cast_neg, Int.cast_one]
  refine ⟨by rw [e]; exact (abs_le.mp (b hy)).1, by rw [e]; exact (abs_le.mp (b hz)).1, (abs_le.mp (b hy)).2, (abs_le.mp (b hz)).2, fun h => Bool.noConfusion h, fun r hr => ?_⟩
  rw [show (r.1 : ℝ) + r.2.1 * (y / x) + r.2.2 * (z / x) = (r.1 * x + r.2.1 * y + r.2.2 * z) / x by field_simp]
  exact div_nonneg (h r hr) hx.le

/-- The view `(m 0, m 1, m 2)` is in the domain of chart 0 or chart 2, up to a factor. -/
theorem c5_view_chart {m : Fin 3 → ℝ} (hm : m ≠ 0) (h2 : 0 ≤ m 2) (h1 : |m 1| ≤ τ * m 0) :
    ∃ (i : Fin 3) (c p q : ℝ), c ≠ 0 ∧ (Symmetry.c5 i).View p q ∧ c • (m ∘ shift i) = ![1, p, q] := by
  have h0 : 0 ≤ m 0 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) tan36_pos
  have h1 : |m 1| ≤ 8 / 11 * m 0 := h1.trans (mul_le_mul_of_nonneg_right (by linarith [tan36_upper]) h0)
  have h1' := abs_le.mp h1
  rcases le_or_gt (m 2) (m 0) with h | h
  · have hx : 0 < m 0 := lt_of_le_of_ne h0 fun h0 => hm (by funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;> linarith)
    refine ⟨0, (m 0)⁻¹, m 1 / m 0, m 2 / m 0, inv_ne_zero hx.ne', c5_view_mk hx (by linarith) (by rwa [abs_of_nonneg h2]) ?_, ?_⟩
    · show ∀ r ∈ [((0, 0, 1) : Pt), (8, -11, 0), (8, 11, 0)], _
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      push_cast
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · funext i; fin_cases i <;> simp [shift, hx.ne', div_eq_inv_mul]
  · have hx : 0 < m 2 := h0.trans_lt h
    refine ⟨2, (m 2)⁻¹, m 0 / m 2, m 1 / m 2, inv_ne_zero hx.ne', c5_view_mk hx (by rw [abs_of_nonneg h0]; exact h.le) (by linarith) ?_, ?_⟩
    · show ∀ r ∈ [((1, 0, 0) : Pt), (0, 8, -11), (0, 8, 11)], _
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      push_cast
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · funext i; fin_cases i <;> simp [shift, hx.ne', div_eq_inv_mul]

theorem c5_low {i : ℕ} {p q : ℝ} (h : (Symmetry.c5 i).View p q) : |p| ≤ 1 ∧ |q| ≤ 1 := by
  have h1 := h.low_p
  have h2 := h.low_q
  rw [show (Symmetry.c5 i).low = -1 from rfl, Int.cast_neg, Int.cast_one] at h1 h2
  exact ⟨abs_le.mpr ⟨h1, h.p_le⟩, abs_le.mpr ⟨h2, h.q_le⟩⟩

theorem c5_cell {n u : Fin 3 → ℝ} {t : ℝ} (h : |40 * u 2| ≤ 13 * |t|) (i : Fin 3) : Cell (Symmetry.c5 i).rad (Symmetry.c5 i).walls (n ∘ shift i) t (u ∘ shift i) := by
  intro w hw
  fin_cases i
  all_goals
    obtain rfl := List.mem_singleton.mp hw
    simpa [Wall.Holds, vec, dotProduct, Fin.sum_univ_three, shift] using h

/-- **The reduction for solids with a fivefold axis.** -/
theorem c5_reduces {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hG : IsFiniteGroup G) (hz : axisTurn ∈ G) : Symmetry.ReducesCharts Symmetry.c5 G where
  group := hG
  low _ _ _ h := c5_low h
  cell _ h _ _ hq hR i := c5_cell (c5_wall hG hz h hq hR) i
  view n hn := by
    obtain ⟨g, hg, s, hs, h2, h1⟩ := c5_view hG hz n
    have hm : s • (g *ᵥ n) ≠ 0 := fun h0 => hn <| by
      have : g *ᵥ n = 0 := (smul_eq_zero.mp h0).resolve_left hs
      rw [← Matrix.one_mulVec n, ← mul_eq_one_comm.mp (hG.orth g hg), ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
    obtain ⟨i, c, p, q, hc, hv, e⟩ := c5_view_chart hm h2 h1
    exact ⟨g, hg, i, c * s, p, q, mul_ne_zero hc hs, hv, by rw [mul_smul]; exact e⟩

/-! ### The theorem about a solid -/

section
variable {J : Type*} {V : J → Fin 3 → ℝ}

/-- No plane contains all vertices: its normal would be 0. -/
theorem eq_zero_of_axisTurn (h5 : ∀ j, ∃ j', axisTurn *ᵥ V j = V j') {j j₁ j₂ : J} (hx : V j 0 ≠ 0) (hz : V j₁ 2 ≠ V j₂ 2) {a : Fin 3 → ℝ} {c : ℝ}
    (h : ∀ j, a ⬝ᵥ V j = c) : a = 0 := by
  have hpos := axisTurn_pos
  have hτ := tan36_pos
  -- a vertex off the axis, and its images under one and two turns
  obtain ⟨j', e⟩ := h5 j
  obtain ⟨j'', e'⟩ := h5 j'
  have h0 := h j; have h1 := h j'; have h2 := h j''; have h3 := h j₁; have h4 := h j₂
  rw [← e', ← e] at h2
  rw [← e] at h1
  simp only [axisTurn_mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h0 h1 h2 h3 h4
  generalize V j 0 = x at *; generalize V j 1 = y at *; generalize V j 2 = z at *
  field_simp at h1 h2
  have hB : a 1 * x - a 0 * y = τ * (a 0 * x + a 1 * y) := by
    refine mul_left_cancel₀ (mul_pos two_pos hτ).ne' ?_
    linear_combination h1 - (1 + τ ^ 2) * h0
  have hA : a 0 * x + a 1 * y = 0 := by
    have : (4 * τ ^ 2 * (1 + τ ^ 2)) * (a 0 * x + a 1 * y) = 0 := by
      linear_combination -h2 + (1 + τ ^ 2) ^ 2 * h0 + 4 * τ * (1 - τ ^ 2) * hB
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  rw [hA, mul_zero] at hB
  have hr : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have a0 : a 0 = 0 := (mul_eq_zero.mp (by linear_combination x * hA - y * hB : a 0 * (x ^ 2 + y ^ 2) = 0)).resolve_right hr
  have a1 : a 1 = 0 := (mul_eq_zero.mp (by linear_combination y * hA + x * hB : a 1 * (x ^ 2 + y ^ 2) = 0)).resolve_right hr
  rw [a0, a1] at h3 h4
  have a2 : a 2 = 0 := (mul_eq_zero.mp (by linear_combination h3 - h4 : a 2 * (V j₁ 2 - V j₂ 2) = 0)).resolve_right (sub_ne_zero.mpr hz)
  funext i
  fin_cases i
  exacts [a0, a1, a2]

/-- **A solid with a fivefold axis is a nopert**, if its root boxes are covered in all view charts. -/
theorem isNopert_of_covered_c5 [Fintype J] (h5 : ∀ j, ∃ j', axisTurn *ᵥ V j = V j') {j j₁ j₂ : J} (hx : V j 0 ≠ 0) (hz : V j₁ 2 ≠ V j₂ 2)
    (H : ∀ i : Fin 3, ∀ c < 4, Covered (fun j => V j ∘ shift i) (.c5 i) [] c root) : IsNopert (verts V) := by
  have h0 : ∀ {a : Fin 3 → ℝ} {c : ℝ}, (∀ j, a ⬝ᵥ V j = c) → a = 0 := eq_zero_of_axisTurn h5 hx hz
  have : Nonempty J := ⟨j⟩
  have hG := symmetries_group (span_eq_top h0)
  refine ⟨fun hcop => ?_, not_isRupert_of_covered_charts (c5_reduces hG ⟨axisTurn_orth, h5⟩) (acts_symmetries V) (T := fun _ => []) (fun _ _ h => absurd h List.not_mem_nil) H⟩
  obtain ⟨a, ha0, c, ha⟩ := exists_normal hcop
  exact ha0 (h0 fun j => ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

end

end Compact

end
