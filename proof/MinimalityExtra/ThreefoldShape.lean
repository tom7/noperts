module

public import MinimalityExtra.ThreefoldNear

/-!
# Symmetric solids near the SeptopertM18

A solid `w` near the SeptopertM18 is called symmetric if, after an isometry, every permutation of the three coordinates permutes its
vertices. The isometry may be far from the identity. Here such a solid is written as `w 6 + s • cap x z p`, with unit vectors `p` that have the
same product for any two of them (`shape`). `x`, `z`, `s`, `p` are continuous functions of `w` (`eventually_shape`).

Proof: The distances between the vertices of the SeptopertM18 tell the kinds of vertices apart. So a permutation of the coordinates permutes the
three neighbors of the apex, and the other three vertices in the same way. Different permutations of the coordinates give different permutations of
the neighbors, since the solid is not flat. So all six permutations of the neighbors occur, and the products of the edges at the apex do not
change under them.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace ThreefoldNear

open Robust ArcCap

/-- The SeptopertM18 with integer coordinates. -/
noncomputable def m18 : Fin 7 → ℝ³ :=
  ![!₂[-18, 9, 9], !₂[9, -18, 9], !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3], !₂[3, 3, 17], !₂[-9, -9, -9]]

/-- The squares of the distances between the vertices of the SeptopertM18. -/
def sqd : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1458, 1458, 1297, 541, 541, 729], ![1458, 0, 1458, 541, 1297, 541, 729], ![1458, 1458, 0, 541, 541, 1297, 729],
    ![1297, 541, 541, 0, 392, 392, 964], ![541, 1297, 541, 392, 0, 392, 964], ![541, 541, 1297, 392, 392, 0, 964],
    ![729, 729, 729, 964, 964, 964, 0]]

/-- The labels of the neighbors of the apex. -/
def up (k : Fin 3) : Fin 7 := ![0, 1, 2] k

/-- The labels of the three other vertices. -/
def low (k : Fin 3) : Fin 7 := ![3, 4, 5] k

theorem sq_norm_m18 (i j : Fin 7) : ‖m18 i - m18 j‖ ^ 2 = sqd i j := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  fin_cases i <;> fin_cases j <;> simp [m18, sqd] <;> norm_num

theorem sqd_le (i j : Fin 7) : sqd i j ≤ 1458 := by revert i j; decide

theorem norm_m18_le (i j : Fin 7) : ‖m18 i - m18 j‖ < 39 := by
  have h1 := sq_norm_m18 i j
  have h2 : (sqd i j : ℝ) ≤ 1458 := by exact_mod_cast sqd_le i j
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [h1]; linarith)

/-- Close to the SeptopertM18. -/
def Near (w : Fin 7 → ℝ³) : Prop := ∀ i, ‖w i - m18 i‖ < 1 / 1000

theorem Near.dist {w : Fin 7 → ℝ³} (h : Near w) (i j : Fin 7) : |‖w i - w j‖ - ‖m18 i - m18 j‖| < 1 / 500 := by
  have h1 := abs_norm_sub_norm_le (w i - w j) (m18 i - m18 j)
  have h2 : w i - w j - (m18 i - m18 j) = (w i - m18 i) - (w j - m18 j) := by abel
  rw [h2] at h1
  have h3 := norm_sub_le (w i - m18 i) (w j - m18 j)
  linarith [h i, h j]

/-- Distances that are almost the same come from equal distances in the SeptopertM18. -/
theorem sqd_eq {w w' : Fin 7 → ℝ³} (h : Near w) (h' : Near w') {i j k l : Fin 7} (e : |‖w i - w j‖ - ‖w' k - w' l‖| < 1 / 200) :
    sqd k l = sqd i j := by
  have a1 := abs_lt.1 (h.dist i j)
  have a2 := abs_lt.1 (h'.dist k l)
  have a3 := abs_lt.1 e
  have b1 := norm_m18_le i j
  have b2 := norm_m18_le k l
  have c1 := norm_nonneg (m18 i - m18 j)
  have c2 := norm_nonneg (m18 k - m18 l)
  have d1 := sq_norm_m18 i j
  have d2 := sq_norm_m18 k l
  generalize ‖m18 i - m18 j‖ = a at *
  generalize ‖m18 k - m18 l‖ = b at *
  have e1 : (sqd k l : ℝ) < sqd i j + 1 := by nlinarith
  have e2 : (sqd i j : ℝ) < sqd k l + 1 := by nlinarith
  norm_cast at e1 e2
  omega

theorem labels_up : ∀ a b c d : Fin 7, sqd b a = 729 → sqd c a = 729 → sqd d a = 729 → sqd b c = 1458 → sqd b d = 1458 →
    sqd c d = 1458 → a = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), b = up (ρ 0) ∧ c = up (ρ 1) ∧ d = up (ρ 2) := by decide +kernel

theorem labels_low : ∀ (e : Fin 7) (k : Fin 3), sqd e (up k) = 1297 → e = low k := by decide

/-- A map of the labels that keeps the distances of the SeptopertM18 is a permutation of the three edges at the apex. -/
theorem exists_label_perm {σ : Fin 7 → Fin 7} (h : ∀ i j, sqd (σ i) (σ j) = sqd i j) :
    σ 6 = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), ∀ k, σ (up k) = up (ρ k) ∧ σ (low k) = low (ρ k) := by
  obtain ⟨h6, ρ, h0, h1, h2⟩ := labels_up (σ 6) (σ 0) (σ 1) (σ 2) (h 0 6) (h 1 6) (h 2 6) (h 0 1) (h 0 2) (h 1 2)
  have hu : ∀ k, σ (up k) = up (ρ k) := by
    intro k; fin_cases k
    exacts [h0, h1, h2]
  refine ⟨h6, ρ, fun k => ⟨hu k, labels_low _ _ ?_⟩⟩
  rw [← hu, h]
  revert k; decide

/-- The edges at the apex span the space. -/
theorem eq_zero_of_inner {d : Fin 3 → ℝ³} (h : ∀ i, ‖d i - (m18 (up i) - m18 6)‖ < 1) {y : ℝ³} (hy : ∀ i, ⟪d i, y⟫ = 0) : y = 0 := by
  have key : ∀ i, ⟪m18 (up i) - m18 6, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    intro i
    have h1 : ⟪m18 (up i) - m18 6, y⟫ = -⟪d i - (m18 (up i) - m18 6), y⟫ := by rw [inner_sub_left (d i), hy]; ring
    have h2 := abs_real_inner_le_norm (d i - (m18 (up i) - m18 6)) y
    rw [h1, neg_sq, sq_le_sq, abs_norm]
    exact h2.trans (mul_le_of_le_one_left (norm_nonneg _) (h i).le)
  have h3 : ⟪m18 (up 0) - m18 6, y⟫ ^ 2 + ⟪m18 (up 1) - m18 6, y⟫ ^ 2 + ⟪m18 (up 2) - m18 6, y⟫ ^ 2 = 729 * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner3]
    simp [m18, up]
    ring
  have h4 : ‖y‖ ^ 2 ≤ 0 := by linarith [key 0, key 1, key 2, sq_nonneg ‖y‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

/-- After an isometry, every permutation of the coordinates permutes the vertices. -/
def Symm (w : Fin 7 → ℝ³) : Prop :=
  ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- Every permutation of the three edges at the apex keeps all distances between vertices. -/
theorem Symm.norm_perm {w : Fin 7 → ℝ³} (h : Symm w) (hw : Near w) (ρ : Equiv.Perm (Fin 3)) :
    ∃ σ : Fin 7 → Fin 7, (∀ i j, ‖w (σ i) - w (σ j)‖ = ‖w i - w j‖) ∧ σ 6 = 6 ∧
      ∀ k, σ (up k) = up (ρ k) ∧ σ (low k) = low (ρ k) := by
  obtain ⟨g, hg⟩ := h
  choose σ hσ using hg
  have hn : ∀ π i j, ‖w (σ π i) - w (σ π j)‖ = ‖w i - w j‖ := by
    intro π i j
    rw [← dist_eq_norm, ← dist_eq_norm, ← g.dist_map, ← g.dist_map (w i), EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp only [← hσ]
    rw [Equiv.sum_comp π fun k => dist (g (w i) k) (g (w j) k) ^ 2]
  have hl := fun π => exists_label_perm (σ := σ π) fun i j => sqd_eq hw hw (by rw [hn]; norm_num)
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
      refine eq_zero_of_inner (d := fun i => w (up i) - w 6) (fun i => ?_) fun i => ?_
      · have h1 : w (up i) - w 6 - (m18 (up i) - m18 6) = (w (up i) - m18 (up i)) - (w 6 - m18 6) := by abel
        rw [h1]
        linarith [norm_sub_le (w (up i) - m18 (up i)) (w 6 - m18 6), hw (up i), hw 6]
      · rw [← g.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        have h2 : g.linearIsometryEquiv (w (up i) - w 6) = g (w (up i)) - g (w 6) := g.map_vsub _ _
        rw [h2, inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        simp only [PiLp.sub_apply, hs _ (Or.inl rfl), hs _ (Or.inr ⟨i, rfl⟩), sub_self]
    have he0 : e = 0 := by simpa using hy
    have := congrArg (fun x : ℝ³ => x (π k)) he0
    simp [e, hk'] at this
  obtain ⟨π, rfl⟩ := Finite.injective_iff_surjective.1 hinj ρ
  exact ⟨σ π, hn π, h6 π, hR π⟩

/-! ## The parameters -/

/-- The length of the edges at the apex. -/
noncomputable def len (w : Fin 7 → ℝ³) : ℝ := ‖w 0 - w 6‖

/-- The product of two edges at the apex. -/
noncomputable def edgeProd (w : Fin 7 → ℝ³) : ℝ := ⟪w 0 - w 6, w 1 - w 6⟫

/-- The difference `z - x`. -/
noncomputable def parY (w : Fin 7 → ℝ³) : ℝ :=
  (⟪w 3 - w 6, w 0 - w 6⟫ - ⟪w 3 - w 6, w 1 - w 6⟫) / (len w ^ 2 - edgeProd w)

/-- The parameter `x`. -/
noncomputable def parX (w : Fin 7 → ℝ³) : ℝ :=
  (⟪w 3 - w 6, w 1 - w 6⟫ - edgeProd w * parY w) / (len w ^ 2 + 2 * edgeProd w)

/-- The edges at the apex, divided by their length. -/
noncomputable def dirs (w : Fin 7 → ℝ³) (i : Fin 3) : ℝ³ := (len w)⁻¹ • (w (up i) - w 6)

theorem exists_perm01 : ∀ i j : Fin 3, i ≠ j → ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = i ∧ ρ 1 = j := by decide

theorem inner_of_norms (x y : ℝ³) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]; ring

/-- **The form of a symmetric solid near the SeptopertM18.** -/
theorem Symm.shape {w : Fin 7 → ℝ³} (h : Symm w) (hw : Near w) (hs : 0 < len w) (h1 : 0 < len w ^ 2 - edgeProd w)
    (h2 : 0 < len w ^ 2 + 2 * edgeProd w) : Sym (edgeProd w / len w ^ 2) (dirs w) ∧
      ∀ i, w (![6, 0, 1, 2, 3, 4, 5] i) = w 6 + len w • cap (parX w) (parX w + parY w) (dirs w) i := by
  have uu : ∀ ρ : Equiv.Perm (Fin 3), ∀ i j, ⟪w (up (ρ i)) - w 6, w (up (ρ j)) - w 6⟫ = ⟪w (up i) - w 6, w (up j) - w 6⟫ := by
    intro ρ i j
    obtain ⟨σ, hn, h6, hσ⟩ := h.norm_perm hw ρ
    have a1 := hn (up i) 6
    have a2 := hn (up j) 6
    have a3 := hn (up i) (up j)
    rw [h6, (hσ i).1] at a1
    rw [h6, (hσ j).1] at a2
    rw [(hσ i).1, (hσ j).1] at a3
    rw [inner_of_norms, inner_of_norms (w (up i) - w 6), sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, a1, a2, a3]
  have lu : ∀ ρ : Equiv.Perm (Fin 3), ∀ i j, ⟪w (low (ρ i)) - w 6, w (up (ρ j)) - w 6⟫ = ⟪w (low i) - w 6, w (up j) - w 6⟫ := by
    intro ρ i j
    obtain ⟨σ, hn, h6, hσ⟩ := h.norm_perm hw ρ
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
    refine eq_zero_of_inner (d := fun i => w (up i) - w 6) (fun i => ?_) fun j => ?_
    · have e : w (up i) - w 6 - (m18 (up i) - m18 6) = (w (up i) - m18 (up i)) - (w 6 - m18 6) := by abel
      rw [e]
      linarith [norm_sub_le (w (up i) - m18 (up i)) (w 6 - m18 6), hw (up i), hw 6]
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

/-! ## Values at the SeptopertM18, and continuity -/

theorem len_m18 : len m18 = 27 := by
  have h := sq_norm_m18 0 6
  have h1 : ((sqd 0 6 : ℕ) : ℝ) = 27 ^ 2 := by norm_num [sqd]
  rw [h1] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

theorem edgeProd_m18 : edgeProd m18 = 0 := by
  rw [edgeProd, inner3]; simp [m18]; norm_num

theorem parY_m18 : parY m18 = -42 / 81 := by
  rw [parY, len_m18, edgeProd_m18, inner3, inner3]; simp [m18]; norm_num

theorem parX_m18 : parX m18 = 64 / 81 := by
  rw [parX, len_m18, edgeProd_m18, inner3]; simp [m18]; norm_num

theorem dirs_m18 (i : Fin 3) : dirs m18 i = edgesM18 i := by
  rw [dirs, len_m18]
  ext j
  fin_cases i <;> fin_cases j <;> simp [m18, up, edgesM18] <;> norm_num

theorem continuous_len : Continuous len := by unfold len; fun_prop

theorem continuous_edgeProd : Continuous edgeProd := by unfold edgeProd; fun_prop

theorem continuousAt_parY : ContinuousAt parY m18 := by
  unfold parY
  refine ContinuousAt.div (by fun_prop) ((continuous_len.pow 2).sub continuous_edgeProd).continuousAt ?_
  rw [len_m18, edgeProd_m18]; norm_num

theorem continuousAt_parX : ContinuousAt parX m18 := by
  unfold parX
  refine ContinuousAt.div (ContinuousAt.sub (by fun_prop) (continuous_edgeProd.continuousAt.mul continuousAt_parY))
    ((continuous_len.pow 2).add (continuous_const.mul continuous_edgeProd)).continuousAt ?_
  rw [len_m18, edgeProd_m18]; norm_num

theorem continuousAt_dirs (i : Fin 3) : ContinuousAt (fun w => dirs w i) m18 := by
  unfold dirs
  refine ContinuousAt.smul (continuous_len.continuousAt.inv₀ (by rw [len_m18]; norm_num)) (by fun_prop)

theorem eventually_near : ∀ᶠ w in 𝓝 m18, Near w := by
  refine eventually_all.2 fun i => ?_
  have : ContinuousAt (fun w : Fin 7 → ℝ³ => ‖w i - m18 i‖) m18 :=
    ((continuous_apply i).sub continuous_const).norm.continuousAt
  exact this.eventually (gt_mem_nhds (by simp))

/-- **Near the SeptopertM18, the symmetric solids are the solids `a + s • cap x z p`** with `x`, `z`, `p` close to those of the SeptopertM18. The product
`g` of two unit edges has the sign of the product of two edges of `w`. -/
theorem eventually_shape {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 m18, Symm w → ∃ (x z g s : ℝ) (p : Fin 3 → ℝ³),
    |x - 64 / 81| < ε ∧ |z - 22 / 81| < ε ∧ |g| < ε ∧ 0 < s ∧ Sym g p ∧ (∀ i, ‖p i - edgesM18 i‖ < ε) ∧
      (∀ i, w (![6, 0, 1, 2, 3, 4, 5] i) = w 6 + s • cap x z p i) ∧
      (g = ⟪w 0 - w 6, w 1 - w 6⟫ / s ^ 2) := by
  have cl := continuous_len.continuousAt (x := m18)
  have cg := continuous_edgeProd.continuousAt (x := m18)
  have e1 : ∀ᶠ w in 𝓝 m18, 0 < len w := cl.eventually (lt_mem_nhds (by rw [len_m18]; norm_num))
  have e2 : ∀ᶠ w in 𝓝 m18, 0 < len w ^ 2 - edgeProd w :=
    ((cl.pow 2).sub cg).eventually (lt_mem_nhds (by
      change 0 < len m18 ^ 2 - edgeProd m18; rw [len_m18, edgeProd_m18]; norm_num))
  have e3 : ∀ᶠ w in 𝓝 m18, 0 < len w ^ 2 + 2 * edgeProd w :=
    ((cl.pow 2).add (cg.const_mul 2)).eventually (lt_mem_nhds (by
      change 0 < len m18 ^ 2 + 2 * edgeProd m18; rw [len_m18, edgeProd_m18]; norm_num))
  have e4 : ∀ᶠ w in 𝓝 m18, |parX w - 64 / 81| < ε :=
    (continuousAt_parX.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simpa [parX_m18] using hε))
  have e5 : ∀ᶠ w in 𝓝 m18, |parX w + parY w - 22 / 81| < ε :=
    ((continuousAt_parX.add continuousAt_parY).sub continuousAt_const).abs.eventually
      (gt_mem_nhds (by
        change |parX m18 + parY m18 - 22 / 81| < ε; rw [parX_m18, parY_m18]; norm_num; exact hε))
  have e6 : ∀ᶠ w in 𝓝 m18, |edgeProd w / len w ^ 2| < ε :=
    (cg.div (cl.pow 2) (by change len m18 ^ 2 ≠ 0; rw [len_m18]; norm_num)).abs.eventually
      (gt_mem_nhds (by
        change |edgeProd m18 / len m18 ^ 2| < ε; rw [edgeProd_m18, zero_div, abs_zero]; exact hε))
  have e7 : ∀ᶠ w in 𝓝 m18, ∀ i, ‖dirs w i - edgesM18 i‖ < ε := by
    refine eventually_all.2 fun i => ?_
    exact ((continuousAt_dirs i).sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [dirs_m18] using hε))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, eventually_near] with w a1 a2 a3 a4 a5 a6 a7 a8 hs
  obtain ⟨b1, b2⟩ := hs.shape a8 a1 a2 a3
  exact ⟨_, _, _, _, _, a4, a5, a6, a1, b1, a7, b2, rfl⟩

/-- Statements about all solids near the SeptopertM18, with a radius for each vertex. -/
theorem exists_radius_of_eventually {P : (Fin 7 → ℝ³) → Prop} (h : ∀ᶠ w in 𝓝 m18, P w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - m18 i‖ < ε) → P w := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun w hw => H ((dist_pi_lt_iff hε).2 fun i => by rw [dist_eq_norm]; exact hw i)⟩

end ThreefoldNear
