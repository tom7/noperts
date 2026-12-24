module

public import MinimalityExtra
public import MinimalityExtra.ThreefoldShape
public import MinimalityExtra.SideRow

/-!
# Symmetric solids near a given one

`ThreefoldShape.lean` writes the symmetric solids near the SeptopertM18 as `w 6 + s • cap x z p`. The proof uses little about the SeptopertM18: right
angles at the apex, and distances between the vertices that tell the kinds of vertices apart. Here the same is proved for every base solid `v`
with these properties (`Base`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace ThreefoldNear

open Robust ArcCap

/-- What is used about the base solid `v = v 6 + L • cap x₀ z₀ q`: its edges at the apex are orthogonal, the squares `D i j` of its distances are integers
up to `1458`, and a map of the labels that keeps them is a permutation of the three edges at the apex. -/
structure Base (v : Fin 7 → ℝ³) (D : Fin 7 → Fin 7 → ℕ) (x₀ z₀ L : ℝ) (q : Fin 3 → ℝ³) : Prop where
  sq_norm : ∀ i j, ‖v i - v j‖ ^ 2 = D i j
  le : ∀ i j, D i j ≤ 1458
  labels : ∀ σ : Fin 7 → Fin 7, (∀ i j, D (σ i) (σ j) = D i j) → σ 6 = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), ∀ k, σ (up k) = up (ρ k) ∧ σ (low k) = low (ρ k)
  one_le : 1 ≤ L
  sym : Sym 0 q
  eq : ∀ i, v (![6, 0, 1, 2, 3, 4, 5] i) = v 6 + L • cap x₀ z₀ q i

namespace Base

variable {v : Fin 7 → ℝ³} {D : Fin 7 → Fin 7 → ℕ} {x₀ z₀ L : ℝ} {q : Fin 3 → ℝ³}

/-- Close to `v`. -/
def Near (v w : Fin 7 → ℝ³) : Prop := ∀ i, ‖w i - v i‖ < 1 / 1000

theorem edge (H : Base v D x₀ z₀ L q) (k : Fin 3) : v (up k) - v 6 = L • q k := by
  rw [sub_eq_iff_eq_add']
  fin_cases k
  exacts [H.eq 1, H.eq 2, H.eq 3]

theorem edge3 (H : Base v D x₀ z₀ L q) : v 3 - v 6 = L • (z₀ • q 0 + x₀ • q 1 + x₀ • q 2) := by
  rw [sub_eq_iff_eq_add']; exact H.eq 4

theorem norm_le (H : Base v D x₀ z₀ L q) (i j : Fin 7) : ‖v i - v j‖ < 39 := by
  have h1 := H.sq_norm i j
  have h2 : (D i j : ℝ) ≤ 1458 := by exact_mod_cast H.le i j
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [h1]; linarith)

/-- The edges at the apex span the space. -/
theorem eq_zero_of_inner (H : Base v D x₀ z₀ L q) {d : Fin 3 → ℝ³} (h : ∀ i, ‖d i - (v (up i) - v 6)‖ < 1 / 2) {y : ℝ³} (hy : ∀ i, ⟪d i, y⟫ = 0) :
    y = 0 := by
  have key : ∀ i, ⟪v (up i) - v 6, y⟫ ^ 2 ≤ (1 / 2 * ‖y‖) ^ 2 := by
    intro i
    have h1 : ⟪v (up i) - v 6, y⟫ = -⟪d i - (v (up i) - v 6), y⟫ := by rw [inner_sub_left (d i), hy]; ring
    have h2 := abs_real_inner_le_norm (d i - (v (up i) - v 6)) y
    rw [h1, neg_sq, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * ‖y‖)]
    exact h2.trans (mul_le_mul_of_nonneg_right (h i).le (norm_nonneg _))
  have E := H.sym.edges
  have h3 := gram4 (q 0) (q 1) (q 2) y 0 E.h0 E.h1 E.h2 E.h01 E.h02 E.h12 (by norm_num)
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  rw [H.edge, real_inner_smul_left, real_inner_comm] at k0 k1 k2
  rw [real_inner_self_eq_norm_sq] at h3
  have h5 : ‖y‖ ^ 2 ≤ L ^ 2 * ‖y‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ H.one_le)
  have h4 : ‖y‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

theorem Near.dist {w : Fin 7 → ℝ³} (h : Near v w) (i j : Fin 7) : |‖w i - w j‖ - ‖v i - v j‖| < 1 / 500 := by
  have h1 := abs_norm_sub_norm_le (w i - w j) (v i - v j)
  have h2 : w i - w j - (v i - v j) = (w i - v i) - (w j - v j) := by abel
  rw [h2] at h1
  have h3 := norm_sub_le (w i - v i) (w j - v j)
  linarith [h i, h j]

/-- Distances that are almost the same come from equal distances in `v`. -/
theorem sq_eq (H : Base v D x₀ z₀ L q) {w w' : Fin 7 → ℝ³} (h : Near v w) (h' : Near v w') {i j k l : Fin 7} (e : |‖w i - w j‖ - ‖w' k - w' l‖| < 1 / 200) :
    D k l = D i j := by
  have a1 := abs_lt.1 (h.dist i j)
  have a2 := abs_lt.1 (h'.dist k l)
  have a3 := abs_lt.1 e
  have b1 := H.norm_le i j
  have b2 := H.norm_le k l
  have c1 := norm_nonneg (v i - v j)
  have c2 := norm_nonneg (v k - v l)
  have d1 := H.sq_norm i j
  have d2 := H.sq_norm k l
  generalize ‖v i - v j‖ = a at *
  generalize ‖v k - v l‖ = b at *
  have e1 : (D k l : ℝ) < D i j + 1 := by nlinarith
  have e2 : (D i j : ℝ) < D k l + 1 := by nlinarith
  norm_cast at e1 e2
  omega

/-- Every permutation of the three edges at the apex keeps all distances between vertices. -/
theorem norm_perm (H : Base v D x₀ z₀ L q) {w : Fin 7 → ℝ³} (h : Symm w) (hw : Near v w) (ρ : Equiv.Perm (Fin 3)) :
    ∃ σ : Fin 7 → Fin 7, (∀ i j, ‖w (σ i) - w (σ j)‖ = ‖w i - w j‖) ∧ σ 6 = 6 ∧
      ∀ k, σ (up k) = up (ρ k) ∧ σ (low k) = low (ρ k) := by
  obtain ⟨g, hg⟩ := h
  choose σ hσ using hg
  have hn : ∀ π i j, ‖w (σ π i) - w (σ π j)‖ = ‖w i - w j‖ := by
    intro π i j
    rw [← dist_eq_norm, ← dist_eq_norm, ← g.dist_map, ← g.dist_map (w i), EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp only [← hσ]
    rw [Equiv.sum_comp π fun k => dist (g (w i) k) (g (w j) k) ^ 2]
  have hl := fun π => H.labels (σ π) fun i j => H.sq_eq hw hw (by rw [hn]; norm_num)
  choose h6 R hR using hl
  have hinj : Function.Injective R := by
    intro π π' he
    ext k
    by_contra hk
    have hk' : π k ≠ π' k := fun h => hk (by rw [h])
    have hs : ∀ i, (i = 6 ∨ ∃ m, i = up m) → g (w i) (π k) = g (w i) (π' k) := by
      rintro i (rfl | ⟨m, rfl⟩)
      · rw [hσ, hσ, h6, h6]
      · rw [hσ, hσ, (hR π m).1, (hR π' m).1, he]
    let e : ℝ³ := EuclideanSpace.single (π k) 1 - EuclideanSpace.single (π' k) 1
    have hy : g.linearIsometryEquiv.symm e = 0 := by
      refine H.eq_zero_of_inner (d := fun i => w (up i) - w 6) (fun i => ?_) fun i => ?_
      · have h1 : w (up i) - w 6 - (v (up i) - v 6) = (w (up i) - v (up i)) - (w 6 - v 6) := by abel
        rw [h1]
        linarith [norm_sub_le (w (up i) - v (up i)) (w 6 - v 6), hw (up i), hw 6]
      · rw [← g.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        have h2 : g.linearIsometryEquiv (w (up i) - w 6) = g (w (up i)) - g (w 6) := g.map_vsub _ _
        rw [h2, inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        simp only [PiLp.sub_apply, hs _ (Or.inl rfl), hs _ (Or.inr ⟨i, rfl⟩), sub_self]
    have he0 : e = 0 := by simpa using hy
    have := congrArg (fun x : ℝ³ => x (π k)) he0
    simp [e, hk'] at this
  obtain ⟨π, rfl⟩ := Finite.injective_iff_surjective.1 hinj ρ
  exact ⟨σ π, hn π, h6 π, hR π⟩

/-- **The form of a symmetric solid near `v`.** -/
theorem shape (H : Base v D x₀ z₀ L q) {w : Fin 7 → ℝ³} (h : Symm w) (hw : Near v w) (hs : 0 < len w) (h1 : 0 < len w ^ 2 - edgeProd w)
    (h2 : 0 < len w ^ 2 + 2 * edgeProd w) : Sym (edgeProd w / len w ^ 2) (dirs w) ∧
      ∀ i, w (![6, 0, 1, 2, 3, 4, 5] i) = w 6 + len w • cap (parX w) (parX w + parY w) (dirs w) i := by
  have uu : ∀ ρ : Equiv.Perm (Fin 3), ∀ i j, ⟪w (up (ρ i)) - w 6, w (up (ρ j)) - w 6⟫ = ⟪w (up i) - w 6, w (up j) - w 6⟫ := by
    intro ρ i j
    obtain ⟨σ, hn, h6, hσ⟩ := H.norm_perm h hw ρ
    have a1 := hn (up i) 6
    have a2 := hn (up j) 6
    have a3 := hn (up i) (up j)
    rw [h6, (hσ i).1] at a1
    rw [h6, (hσ j).1] at a2
    rw [(hσ i).1, (hσ j).1] at a3
    rw [inner_of_norms, inner_of_norms (w (up i) - w 6), sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, a1, a2, a3]
  have lu : ∀ ρ : Equiv.Perm (Fin 3), ∀ i j, ⟪w (low (ρ i)) - w 6, w (up (ρ j)) - w 6⟫ = ⟪w (low i) - w 6, w (up j) - w 6⟫ := by
    intro ρ i j
    obtain ⟨σ, hn, h6, hσ⟩ := H.norm_perm h hw ρ
    have a1 := hn (low i) 6
    have a2 := hn (up j) 6
    have a3 := hn (low i) (up j)
    rw [h6, (hσ i).2] at a1
    rw [h6, (hσ j).1] at a2
    rw [(hσ i).2, (hσ j).1] at a3
    rw [inner_of_norms, inner_of_norms (w (low i) - w 6), sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, a1, a2, a3]
  have u1 : ∀ i, ⟪w (up i) - w 6, w (up i) - w 6⟫ = len w ^ 2 := by
    intro i
    have e := uu (Equiv.swap 0 i) 0 0
    rw [Equiv.swap_apply_left] at e
    rw [e, real_inner_self_eq_norm_sq]; rfl
  have u2 : ∀ i j, i ≠ j → ⟪w (up i) - w 6, w (up j) - w 6⟫ = edgeProd w := by
    intro i j hij
    obtain ⟨ρ, rfl, rfl⟩ := exists_perm01 i j hij
    exact uu ρ 0 1
  have l1 : ∀ i, ⟪w (low i) - w 6, w (up i) - w 6⟫ = ⟪w 3 - w 6, w 0 - w 6⟫ := by
    intro i
    have e := lu (Equiv.swap 0 i) 0 0
    rw [Equiv.swap_apply_left] at e
    exact e
  have l2 : ∀ i j, i ≠ j → ⟪w (low i) - w 6, w (up j) - w 6⟫ = ⟪w 3 - w 6, w 1 - w 6⟫ := by
    intro i j hij
    obtain ⟨ρ, rfl, rfl⟩ := exists_perm01 i j hij
    exact lu ρ 0 1
  have hY : parY w * (len w ^ 2 - edgeProd w) = ⟪w 3 - w 6, w 0 - w 6⟫ - ⟪w 3 - w 6, w 1 - w 6⟫ := div_mul_cancel₀ _ h1.ne'
  have hX : parX w * (len w ^ 2 + 2 * edgeProd w) = ⟪w 3 - w 6, w 1 - w 6⟫ - edgeProd w * parY w := div_mul_cancel₀ _ h2.ne'
  have hsum : ∀ j, ⟪∑ i, (w (up i) - w 6), w (up j) - w 6⟫ = len w ^ 2 + 2 * edgeProd w := by
    intro j
    rw [sum_inner, Fin.sum_univ_three]
    fin_cases j
    · simp only [Fin.zero_eta, u1, u2 1 0 (by decide), u2 2 0 (by decide)]; ring
    · simp only [Fin.mk_one, u1, u2 0 1 (by decide), u2 2 1 (by decide)]; ring
    · simp only [Fin.reduceFinMk, u1, u2 0 2 (by decide), u2 1 2 (by decide)]; ring
  have hlow : ∀ k, w (low k) - w 6 = parX w • ∑ i, (w (up i) - w 6) + parY w • (w (up k) - w 6) := by
    intro k
    rw [← sub_eq_zero]
    refine H.eq_zero_of_inner (d := fun i => w (up i) - w 6) (fun i => ?_) fun j => ?_
    · have e : w (up i) - w 6 - (v (up i) - v 6) = (w (up i) - v (up i)) - (w 6 - v 6) := by abel
      rw [e]
      linarith [norm_sub_le (w (up i) - v (up i)) (w 6 - v 6), hw (up i), hw 6]
    · rw [real_inner_comm, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hsum]
      by_cases hkj : k = j
      · rw [hkj, l1, u1]; linear_combination -hX - hY
      · rw [l2 _ _ hkj, u2 _ _ hkj]; linear_combination -hX
  have hd : ∀ i, len w • dirs w i = w (up i) - w 6 := fun i => smul_inv_smul₀ hs.ne' _
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [dirs, dirs, real_inner_smul_left, real_inner_smul_right]
    split_ifs with hij
    · rw [hij, u1]; field_simp
    · rw [u2 _ _ hij]; field_simp
  · have hup : ∀ k, w (up k) = w 6 + len w • dirs w k := fun k => by rw [hd]; abel
    have hlo : ∀ k, w (low k) = w 6 + len w • (parX w • ∑ j, dirs w j + parY w • dirs w k) := by
      intro k
      rw [smul_add, smul_comm (len w), smul_comm (len w), Finset.smul_sum, hd]
      simp only [hd]
      rw [← hlow]; abel
    fin_cases i
    · change w 6 = w 6 + len w • (0 : ℝ³); simp
    · exact hup 0
    · exact hup 1
    · exact hup 2
    all_goals
      simp only [cap, capSolid]
    · refine (hlo 0).trans ?_
      rw [Fin.sum_univ_three]; simp; module
    · refine (hlo 1).trans ?_
      rw [Fin.sum_univ_three]; simp; module
    · refine (hlo 2).trans ?_
      rw [Fin.sum_univ_three]; simp; module

/-! ## Values at `v`, and continuity -/

theorem len_eq (H : Base v D x₀ z₀ L q) : len v = L := by
  have h0 : ‖q 0‖ = 1 := norm_eq_one H.sym.edges.h0
  have hL := H.one_le
  change ‖v (up 0) - v 6‖ = L
  rw [H.edge, norm_smul, h0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

theorem edgeProd_eq (H : Base v D x₀ z₀ L q) : edgeProd v = 0 := by
  change ⟪v (up 0) - v 6, v (up 1) - v 6⟫ = 0
  rw [H.edge, H.edge, real_inner_smul_left, real_inner_smul_right, H.sym.edges.h01, mul_zero, mul_zero]

theorem inner3_0 (H : Base v D x₀ z₀ L q) : ⟪v 3 - v 6, v 0 - v 6⟫ = L ^ 2 * z₀ := by
  have E := H.sym.edges
  change ⟪v 3 - v 6, v (up 0) - v 6⟫ = _
  rw [H.edge, H.edge3, real_inner_comm]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right, E.h0, E.h01, E.h02]; ring

theorem inner3_1 (H : Base v D x₀ z₀ L q) : ⟪v 3 - v 6, v 1 - v 6⟫ = L ^ 2 * x₀ := by
  have E := H.sym.edges
  have h10 : ⟪q 1, q 0⟫ = 0 := by rw [real_inner_comm]; exact E.h01
  change ⟪v 3 - v 6, v (up 1) - v 6⟫ = _
  rw [H.edge, H.edge3, real_inner_comm]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right, h10, E.h1, E.h12]; ring

theorem parY_eq (H : Base v D x₀ z₀ L q) : parY v = z₀ - x₀ := by
  have hL : L ≠ 0 := by have := H.one_le; linarith
  rw [parY, H.len_eq, H.edgeProd_eq, H.inner3_0, H.inner3_1]; field_simp; ring

theorem parX_eq (H : Base v D x₀ z₀ L q) : parX v = x₀ := by
  have hL : L ≠ 0 := by have := H.one_le; linarith
  rw [parX, H.len_eq, H.edgeProd_eq, H.inner3_1]; field_simp; ring

theorem dirs_eq (H : Base v D x₀ z₀ L q) (i : Fin 3) : dirs v i = q i := by
  have hL : L ≠ 0 := by have := H.one_le; linarith
  rw [dirs, H.len_eq, H.edge, inv_smul_smul₀ hL]

theorem sq_ne (H : Base v D x₀ z₀ L q) : 0 < L ^ 2 := by have := H.one_le; positivity

theorem continuousAt_parY (H : Base v D x₀ z₀ L q) : ContinuousAt parY v := by
  unfold parY
  refine ContinuousAt.div (by fun_prop) ((continuous_len.pow 2).sub continuous_edgeProd).continuousAt ?_
  rw [H.len_eq, H.edgeProd_eq, sub_zero]; exact H.sq_ne.ne'

theorem continuousAt_parX (H : Base v D x₀ z₀ L q) : ContinuousAt parX v := by
  unfold parX
  refine ContinuousAt.div (ContinuousAt.sub (by fun_prop) (continuous_edgeProd.continuousAt.mul H.continuousAt_parY))
    ((continuous_len.pow 2).add (continuous_const.mul continuous_edgeProd)).continuousAt ?_
  rw [H.len_eq, H.edgeProd_eq, mul_zero, add_zero]; exact H.sq_ne.ne'

theorem continuousAt_dirs (H : Base v D x₀ z₀ L q) (i : Fin 3) : ContinuousAt (fun w => dirs w i) v := by
  unfold dirs
  refine ContinuousAt.smul (continuous_len.continuousAt.inv₀ ?_) (by fun_prop)
  rw [H.len_eq]; have := H.one_le; linarith

theorem eventually_near (v : Fin 7 → ℝ³) : ∀ᶠ w in 𝓝 v, Near v w := by
  refine eventually_all.2 fun i => ?_
  have : ContinuousAt (fun w : Fin 7 → ℝ³ => ‖w i - v i‖) v := ((continuous_apply i).sub continuous_const).norm.continuousAt
  exact this.eventually (gt_mem_nhds (by simp))

/-- **Near `v`, the symmetric solids are the solids `a + s • cap x z p`** with `x`, `z`, `p` close to those of `v`. The product
`g` of two unit edges has the sign of the product of two edges of `w`. -/
theorem eventually_shape (H : Base v D x₀ z₀ L q) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 v, Symm w → ∃ (x z g s : ℝ) (p : Fin 3 → ℝ³),
    |x - x₀| < ε ∧ |z - z₀| < ε ∧ |g| < ε ∧ 0 < s ∧ Sym g p ∧ (∀ i, ‖p i - q i‖ < ε) ∧
      (∀ i, w (![6, 0, 1, 2, 3, 4, 5] i) = w 6 + s • cap x z p i) ∧
      (g = ⟪w 0 - w 6, w 1 - w 6⟫ / s ^ 2) := by
  have cl := continuous_len.continuousAt (x := v)
  have cg := continuous_edgeProd.continuousAt (x := v)
  have e1 : ∀ᶠ w in 𝓝 v, 0 < len w := cl.eventually (lt_mem_nhds (by rw [H.len_eq]; linarith [H.one_le]))
  have e2 : ∀ᶠ w in 𝓝 v, 0 < len w ^ 2 - edgeProd w :=
    ((cl.pow 2).sub cg).eventually (lt_mem_nhds (by
      change 0 < len v ^ 2 - edgeProd v; rw [H.len_eq, H.edgeProd_eq]; simpa using H.sq_ne))
  have e3 : ∀ᶠ w in 𝓝 v, 0 < len w ^ 2 + 2 * edgeProd w :=
    ((cl.pow 2).add (cg.const_mul 2)).eventually (lt_mem_nhds (by
      change 0 < len v ^ 2 + 2 * edgeProd v; rw [H.len_eq, H.edgeProd_eq]; simpa using H.sq_ne))
  have e4 : ∀ᶠ w in 𝓝 v, |parX w - x₀| < ε :=
    (H.continuousAt_parX.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simpa [H.parX_eq] using hε))
  have e5 : ∀ᶠ w in 𝓝 v, |parX w + parY w - z₀| < ε :=
    ((H.continuousAt_parX.add H.continuousAt_parY).sub continuousAt_const).abs.eventually
      (gt_mem_nhds (by
        change |parX v + parY v - z₀| < ε; rw [H.parX_eq, H.parY_eq, add_sub_cancel, sub_self, abs_zero]; exact hε))
  have e6 : ∀ᶠ w in 𝓝 v, |edgeProd w / len w ^ 2| < ε :=
    (cg.div (cl.pow 2) (by change len v ^ 2 ≠ 0; rw [H.len_eq]; exact H.sq_ne.ne')).abs.eventually
      (gt_mem_nhds (by
        change |edgeProd v / len v ^ 2| < ε; rw [H.edgeProd_eq, zero_div, abs_zero]; exact hε))
  have e7 : ∀ᶠ w in 𝓝 v, ∀ i, ‖dirs w i - q i‖ < ε := by
    refine eventually_all.2 fun i => ?_
    exact ((H.continuousAt_dirs i).sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [H.dirs_eq] using hε))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, eventually_near v] with w a1 a2 a3 a4 a5 a6 a7 a8 hs
  obtain ⟨b1, b2⟩ := H.shape hs a8 a1 a2 a3
  exact ⟨_, _, _, _, _, a4, a5, a6, a1, b1, a7, b2, rfl⟩

/-- Statements about all solids near `v`, with a radius for each vertex. -/
theorem exists_radius_of_eventually {P : (Fin 7 → ℝ³) → Prop} (h : ∀ᶠ w in 𝓝 v, P w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - v i‖ < ε) → P w := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun w hw => H ((dist_pi_lt_iff hε).2 fun i => by rw [dist_eq_norm]; exact hw i)⟩

end Base

end ThreefoldNear
