module

public import MinimalityExtra
public import MinimalityExtra.NearSeptopert
public import MinimalityExtra.ThreefoldEdge
public import MinimalityExtra.ThreefoldFace

/-!
# Necessary conditions for a symmetric Nopert

Proof of `SymmetricNopertsSatisfy`. The symmetry gives the form `a + s • cap x z P` with unit vectors `P k` that have the same product `g` for any
two of them (`exists_cap`). The three faces give `0 < z < x` and `1 < 2 x + z` (`shape_of_faces`). In these terms the five conditions are `g ≤ 0`,
`1 / 2 ≤ x - z`, an inequality for a polynomial, `x < 1`, and `0 < faceK x z g`. They follow from `isLocallyRupert_cap`,
`isLocallyRupert_cap_small`, `isLocallyRupert_cap_edge` and `isLocallyRupert_cap_face`.
-/

@[expose] public section

open scoped RealInnerProductSpace EuclideanGeometry

namespace SymmetricNoperts

open Robust ArcCap ThreefoldNear ThreefoldEdge MinimalityExtra

/-- Every permutation of the indices comes from an isometry that fixes `a`. -/
def Symmetric (a : ℝ³) (p q : Fin 3 → ℝ³) : Prop :=
  ∀ π : Equiv.Perm (Fin 3), ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g a = a ∧ ∀ k, g (p k) = p (π k) ∧ g (q k) = q (π k)

theorem Symmetric.linear {a : ℝ³} {p q : Fin 3 → ℝ³} (h : Symmetric a p q) (π : Equiv.Perm (Fin 3)) :
    ∃ L : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ k, L (p k - a) = p (π k) - a ∧ L (q k - a) = q (π k) - a := by
  obtain ⟨g, ga, gk⟩ := h π
  refine ⟨g.linearIsometryEquiv, fun k => ⟨?_, ?_⟩⟩
  · have := g.map_vsub (p k) a
    rwa [ga, (gk k).1] at this
  · have := g.map_vsub (q k) a
    rwa [ga, (gk k).2] at this

theorem exists_perm_pair : ∀ i j : Fin 3, i ≠ j → ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by decide

/-- Three vectors with equal norms and equal products, not in one plane, are multiples of unit vectors as in `Sym`. -/
theorem exists_sym {e : Fin 3 → ℝ³} (h : ∀ (π : Equiv.Perm (Fin 3)) (i j : Fin 3), ⟪e (π i), e (π j)⟫ = ⟪e i, e j⟫) {n : ℝ³}
    (h0 : ⟪n, e 0⟫ = 0) (h1 : ⟪n, e 1⟫ = 0) (h2 : ⟪n, e 2⟫ < 0) :
    ∃ (s g : ℝ) (P : Fin 3 → ℝ³), 0 < s ∧ g < 1 ∧ 0 < 1 + 2 * g ∧ Sym g P ∧ ∀ k, e k = s • P k := by
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪e 0, e 0⟫ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪e 0, e 1⟫ := ⟨_, rfl⟩
  have d : ∀ i, ⟪e i, e i⟫ = A := fun i => by
    have := h (Equiv.swap 0 i) 0 0
    rwa [Equiv.swap_apply_left, ← hA] at this
  have o : ∀ i j, i ≠ j → ⟪e i, e j⟫ = C := fun i j hij => by
    obtain ⟨π, rfl, rfl⟩ := exists_perm_pair i j hij
    rw [h, hC]
  have hA0 : 0 < A := by
    rw [← d 2]
    refine real_inner_self_pos.2 fun h3 => ?_
    rw [h3, inner_zero_right] at h2
    exact lt_irrefl _ h2
  have hCA : C < A := by
    have : 0 < ⟪e 0 - e 2, e 0 - e 2⟫ := by
      refine real_inner_self_pos.2 fun h3 => ?_
      rw [sub_eq_zero] at h3
      rw [← h3, h0] at h2
      exact lt_irrefl _ h2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, d, d, o 0 2 (by decide), o 2 0 (by decide)] at this
    linarith
  have hAC : 0 < A + 2 * C := by
    have : 0 < ⟪e 0 + e 1 + e 2, e 0 + e 1 + e 2⟫ := by
      refine real_inner_self_pos.2 fun h3 => ?_
      have := congrArg (fun y => ⟪n, y⟫) h3
      simp only [inner_add_right, inner_zero_right, h0, h1] at this
      linarith
    simp only [inner_add_left, inner_add_right, d, o 0 1 (by decide), o 1 0 (by decide), o 0 2 (by decide), o 2 0 (by decide), o 1 2 (by decide),
      o 2 1 (by decide)] at this
    linarith
  have hs := Real.sqrt_pos.2 hA0
  have hss : √A * √A = A := Real.mul_self_sqrt hA0.le
  refine ⟨√A, C / A, fun k => (√A)⁻¹ • e k, hs, (div_lt_one hA0).2 hCA, ?_, fun i j => ?_, fun k => (smul_inv_smul₀ hs.ne' _).symm⟩
  · have : 1 + 2 * (C / A) = (A + 2 * C) / A := by field_simp
    rw [this]; positivity
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, hss]
    split_ifs with hij
    · rw [hij, d, inv_mul_cancel₀ hA0.ne']
    · rw [o i j hij]; ring

/-- The coordinates of a vector in a basis `P`. -/
theorem exists_comb {P : Fin 3 → ℝ³} (hP : det3 (P 0) (P 1) (P 2) ≠ 0) (v : ℝ³) : ∃ c : Fin 3 → ℝ, v = comb P c := by
  refine ⟨![det3 v (P 1) (P 2) / det3 (P 0) (P 1) (P 2), det3 (P 0) v (P 2) / det3 (P 0) (P 1) (P 2),
    det3 (P 0) (P 1) v / det3 (P 0) (P 1) (P 2)], ?_⟩
  have h : det3 (P 0) (P 1) (P 2) • v = det3 v (P 1) (P 2) • P 0 + det3 (P 0) v (P 2) • P 1 + det3 (P 0) (P 1) v • P 2 := by
    ext i
    fin_cases i <;> simp [det3] <;> ring
  refine (inv_smul_smul₀ hP v).symm.trans ?_
  rw [h]
  simp only [comb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul, div_eq_inv_mul]

/-- **The symmetric solids are the solids `a + s • cap x z P`.** -/
theorem exists_cap {a : ℝ³} {p q : Fin 3 → ℝ³} (h : Symmetric a p q) {n : ℝ³} (h0 : ⟪n, p 0 - a⟫ = 0) (h1 : ⟪n, p 1 - a⟫ = 0)
    (h2 : ⟪n, p 2 - a⟫ < 0) : ∃ (s g x z : ℝ) (P : Fin 3 → ℝ³), 0 < s ∧ g < 1 ∧ 0 < 1 + 2 * g ∧ Sym g P ∧
      (∀ k, p k - a = s • P k) ∧ ∀ k, q k - a = s • (x • ∑ j, P j + (z - x) • P k) := by
  obtain ⟨s, g, P, hs, hg, hg', hP, hp⟩ := exists_sym (e := fun k => p k - a) (fun π i j => by
    obtain ⟨L, hL⟩ := h.linear π
    rw [← (hL i).1, ← (hL j).1, L.inner_map_map]) h0 h1 h2
  obtain ⟨c, hc⟩ := exists_comb (det3_ne_zero_of_sym hP hg hg') (s⁻¹ • (q 2 - a))
  have hc : q 2 - a = s • comb P c := by rw [← hc, smul_inv_smul₀ hs.ne']
  -- the isometries permute the `P k`
  have key : ∀ π : Equiv.Perm (Fin 3), q (π 2) - a = s • (c 0 • P (π 0) + c 1 • P (π 1) + c 2 • P (π 2)) := by
    intro π
    obtain ⟨L, hL⟩ := h.linear π
    have hLP : ∀ k, L (P k) = P (π k) := fun k => by
      have := (hL k).1
      rw [hp, hp, map_smul] at this
      exact smul_right_injective _ hs.ne' this
    rw [← (hL 2).2, hc, comb, map_smul, map_add, map_add, map_smul, map_smul, map_smul, hLP, hLP, hLP]
  have hc01 : c 0 = c 1 := by
    have k1 := key (Equiv.swap 0 1)
    have k2 := key 1
    have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have e1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have e0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    rw [e2, e1, e0] at k1
    simp only [Equiv.Perm.coe_one, id] at k2
    have k3 := smul_right_injective _ hs.ne' (k1.symm.trans k2)
    have k4 : (c 0 - c 1) • (P 0 - P 1) = 0 := by
      have := sub_eq_zero.2 k3
      rw [← neg_eq_zero, ← this]; module
    refine sub_eq_zero.1 ((smul_eq_zero.1 k4).resolve_right fun h3 => ?_)
    have E := hP.edges
    have h4 := E.h01
    rw [← sub_eq_zero.1 h3, E.h0] at h4
    linarith
  refine ⟨s, g, c 0, c 2, P, hs, hg, hg', hP, hp, fun k => ?_⟩
  have h3 := key (Equiv.swap 2 k)
  rw [← Equiv.sum_comp (Equiv.swap 2 k) P, Fin.sum_univ_three]
  rw [← hc01, Equiv.swap_apply_left] at h3
  rw [Equiv.swap_apply_left, h3]
  module

/-- The three faces give the inequalities between the parameters. -/
theorem shape_of_faces {a : ℝ³} {s x z : ℝ} {p q P : Fin 3 → ℝ³} (hs : 0 < s) (hp : ∀ k, p k - a = s • P k)
    (hq : ∀ k, q k - a = s • (x • ∑ j, P j + (z - x) • P k))
    (F : ∃ n : ℝ³, ⟪n, p 0 - a⟫ = 0 ∧ ⟪n, p 1 - a⟫ = 0 ∧ ⟪n, p 2 - a⟫ < 0 ∧ ∀ k, ⟪n, q k - a⟫ < 0)
    (G : ∃ n : ℝ³, ⟪n, p 1 - p 0⟫ = 0 ∧ ⟪n, q 2 - p 0⟫ = 0 ∧ ⟪n, a - p 0⟫ < 0 ∧ ⟪n, q 0 - p 0⟫ < 0)
    (K : ∃ n : ℝ³, ⟪n, q 1 - q 0⟫ = 0 ∧ ⟪n, q 2 - q 0⟫ = 0 ∧ ⟪n, a - q 0⟫ < 0 ∧ ⟪n, p 0 - q 0⟫ < 0) :
    0 < z ∧ z < x ∧ 1 < 2 * x + z := by
  have ep : ∀ (n : ℝ³) k, ⟪n, p k - a⟫ = s * ⟪n, P k⟫ := fun n k => by rw [hp, real_inner_smul_right]
  have eq : ∀ (n : ℝ³) k, ⟪n, q k - a⟫ = s * (x * (⟪n, P 0⟫ + ⟪n, P 1⟫ + ⟪n, P 2⟫) + (z - x) * ⟪n, P k⟫) := fun n k => by
    rw [hq, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, Fin.sum_univ_three, inner_add_right,
      inner_add_right]
  have sp : ∀ (n u v : ℝ³), ⟪n, u - v⟫ = ⟪n, u - a⟫ - ⟪n, v - a⟫ := fun n u v => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have hsm : ∀ {t : ℝ}, s * t < 0 → t < 0 := fun h => by by_contra! h'; exact absurd h (not_lt.2 (mul_nonneg hs.le h'))
  have hs0 : ∀ {t : ℝ}, s * t = 0 → t = 0 := fun h => (mul_eq_zero.1 h).resolve_left hs.ne'
  obtain ⟨hz, hx⟩ : 0 < z ∧ 0 < x := by
    obtain ⟨n, f0, f1, f2, f3⟩ := F
    have g0 := f3 0
    have g2 := f3 2
    rw [ep] at f0 f1 f2
    rw [eq] at g0 g2
    rw [hs0 f0, hs0 f1] at g0 g2
    have f2 := hsm f2
    exact ⟨by nlinarith [hsm g2], by nlinarith [hsm g0]⟩
  obtain ⟨n, g1, g2, g3, g4⟩ := G
  rw [sp, ep, ep, ← mul_sub] at g1
  rw [sp, ep, eq, ← mul_sub] at g2 g4
  rw [sp, ep, sub_self, inner_zero_right, zero_sub, ← mul_neg] at g3
  have g1 := hs0 g1
  have g2 := hs0 g2
  have g3 := hsm g3
  have g4 := hsm g4
  have g5 : (z - x) * (⟪n, P 0⟫ - ⟪n, P 2⟫) < 0 := by linarith
  have hzx : z ≠ x := by rintro rfl; simp at g5
  have hn : 1 < 2 * x + z := by
    obtain ⟨n, k1, k2, k3, k4⟩ := K
    rw [sp, eq, eq, ← mul_sub] at k1 k2
    rw [sp, eq, sub_self, inner_zero_right, zero_sub, ← mul_neg] at k3
    rw [sp, ep, eq, ← mul_sub] at k4
    have k1 : ⟪n, P 1⟫ - ⟪n, P 0⟫ = 0 := (mul_eq_zero.1 (by linarith [hs0 k1] : (z - x) * (⟪n, P 1⟫ - ⟪n, P 0⟫) = 0)).resolve_left (sub_ne_zero.2 hzx)
    have k2 : ⟪n, P 2⟫ - ⟪n, P 0⟫ = 0 := (mul_eq_zero.1 (by linarith only [hs0 k2] : (z - x) * (⟪n, P 2⟫ - ⟪n,
      P 0⟫) = 0)).resolve_left (sub_ne_zero.2 hzx)
    have k3 := hsm k3
    have k4 := hsm k4
    rw [sub_eq_zero.1 k1, sub_eq_zero.1 k2] at k3 k4
    have k5 : 0 < ⟪n, P 0⟫ := by
      by_contra! h
      linarith only [k3, mul_nonneg (by linarith only [hz, hx] : 0 ≤ 2 * x + z) (neg_nonneg.2 h)]
    by_contra! h
    linarith only [k4, mul_nonneg (sub_nonneg.2 h) k5.le]
  refine ⟨hz, ?_, hn⟩
  rw [sub_eq_zero.1 g1] at g2
  -- `z` times the inequality at `q 0` is `(x - z) (2 x + z - 1)` times a positive number
  have g6 : 0 < (x - z) * ((2 * x + z - 1) * ⟪n, P 0⟫) := by
    have h1 : z * ⟪n, P 2⟫ = (1 - 2 * x) * ⟪n, P 0⟫ := by linear_combination g2
    have h2 := mul_neg_of_pos_of_neg hz g5
    have h3 : z * ((z - x) * (⟪n, P 0⟫ - ⟪n, P 2⟫)) = -((x - z) * ((2 * x + z - 1) * ⟪n, P 0⟫)) := by linear_combination (x - z) * h1
    linarith
  exact sub_pos.1 (pos_of_mul_pos_left g6 (mul_pos (by linarith) (by linarith)).le)

theorem _root_.MinimalityExtra.symmetricNopertsSatisfy : SymmetricNopertsSatisfy := by
  intro a p q hsym F G K hL
  obtain ⟨n, f0, f1, f2, -⟩ := id F
  obtain ⟨s, g, x, z, P, hs, hg, hg', hP, hp, hq⟩ := exists_cap hsym f0 f1 f2
  obtain ⟨hz, hzx, hn⟩ := shape_of_faces hs hp hq F (by obtain ⟨n, h1, h2, h3, -, h4, -⟩ := G; exact ⟨n, h1, h2, h3, h4⟩)
    (by obtain ⟨n, h1, h2, h3, h4⟩ := K; exact ⟨n, h1, h2, h3, h4 0⟩)
  have E := hP.edges
  have hV : ({a, p 0, p 1, p 2, q 0, q 1, q 2} : Finset ℝ³) = Finset.univ.image fun i => a + s • cap x z P i := by
    have hp' : ∀ k, p k = a + s • P k := fun k => eq_add_of_sub_eq' (hp k)
    have hq' : ∀ k, q k = a + s • (x • ∑ j, P j + (z - x) • P k) := fun k => eq_add_of_sub_eq' (hq k)
    have e0 : a = a + s • cap x z P 0 := by change a = a + s • (0 : ℝ³); rw [smul_zero, add_zero]
    have e4 : q 0 = a + s • cap x z P 4 := by
      rw [hq', Fin.sum_univ_three]; change _ = a + s • (z • P 0 + x • P 1 + x • P 2); module
    have e5 : q 1 = a + s • cap x z P 5 := by
      rw [hq', Fin.sum_univ_three]; change _ = a + s • (x • P 0 + z • P 1 + x • P 2); module
    have e6 : q 2 = a + s • cap x z P 6 := by
      rw [hq', Fin.sum_univ_three]; change _ = a + s • (x • P 0 + x • P 1 + z • P 2); module
    have hu : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [hu]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [← e0, ← e4, ← e5, ← e6, hp' 0, hp' 1, hp' 2]
    rfl
  rw [hV] at hL
  have hx1 : x < 1 := by
    by_contra! h
    exact hL (isLocallyRupert_cap_edge hs hP hg hg' hz hzx hn (Or.inl h))
  have hxz : 1 / 2 ≤ x - z := by
    by_contra! h
    exact hL (isLocallyRupert_cap_small hs hP hg hg' hzx h)
  have hg0 : g ≤ 0 := by
    by_contra! h
    exact hL (isLocallyRupert_cap hs hP h hg hz hzx (by linarith) hx1)
  have hE : (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2 ≤ 0 := by
    by_contra! h
    exact hL (isLocallyRupert_cap_edge hs hP hg hg' hz hzx hn (Or.inr h))
  have hK : 0 < ThreefoldFace.faceK x z g := by
    by_contra! h
    exact hL (isLocallyRupert_cap_face hs hP hg hg' hz hzx hn (Or.inl h))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [angle_iff, hp, hp, real_inner_smul_left, real_inner_smul_right, E.h01, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hs hs).le hg0
  · have d1 : p 0 - p 1 = s • (P 0 - P 1) := by rw [smul_sub, ← hp, ← hp]; abel
    have d2 : q 0 - q 1 = (s * (x - z)) • (P 1 - P 0) := by
      rw [← sub_sub_sub_cancel_right (q 0) (q 1) a, hq, hq]; module
    rw [dist_eq_norm, dist_eq_norm, d1, d2, norm_smul, norm_smul, norm_sub_rev (P 1), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos (mul_pos hs (by linarith))]
    nlinarith only [hz, hx1, hxz, mul_nonneg hs.le (norm_nonneg (P 0 - P 1))]
  · have d1 : q 1 - p 2 = s • comb P ![x, z, x - 1] := by
      rw [← sub_sub_sub_cancel_right (q 1) (p 2) a, hq, hp, Fin.sum_univ_three]
      change _ = s • (x • P 0 + z • P 1 + (x - 1) • P 2); module
    have d2 : q 2 - p 0 = s • comb P ![x - 1, x, z] := by
      rw [← sub_sub_sub_cancel_right (q 2) (p 0) a, hq, hp, Fin.sum_univ_three]
      change _ = s • ((x - 1) • P 0 + x • P 1 + z • P 2); module
    rw [d1, d2, real_inner_smul_left, real_inner_smul_right, inner_comb hP, ← mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_pos hs hs).le ?_
    simp only [ht, dt_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · intro m m1 m2 m0
    rw [hp, real_inner_smul_right] at m1 m2 m0
    have m1 := (mul_eq_zero.1 m1).resolve_left hs.ne'
    have m2 := (mul_eq_zero.1 m2).resolve_left hs.ne'
    rw [hp, hq, real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, Fin.sum_univ_three,
      inner_add_right, inner_add_right, m1, m2]
    nlinarith only [hx1, m0]
  · have d1 : q 1 - p 0 = s • comb P ![x - 1, z, x] := by
      rw [← sub_sub_sub_cancel_right (q 1) (p 0) a, hq, hp, Fin.sum_univ_three]
      change _ = s • ((x - 1) • P 0 + z • P 1 + x • P 2); module
    have d2 : midpoint ℝ (p 0) (p 1) - a = (s / 2) • comb P ![1, 1, 0] := by
      have h0 := eq_add_of_sub_eq' (hp 0)
      have h1 := eq_add_of_sub_eq' (hp 1)
      rw [midpoint_eq_smul_add, h0, h1, invOf_eq_inv]
      change _ = (s / 2) • ((1 : ℝ) • P 0 + (1 : ℝ) • P 1 + (0 : ℝ) • P 2); module
    rw [d1, d2, real_inner_smul_left, real_inner_smul_right, inner_comb hP, ← mul_assoc]
    refine mul_pos (mul_pos hs (half_pos hs)) (lt_of_lt_of_eq hK ?_)
    simp only [ThreefoldFace.faceK, ht, dt_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- The hypotheses hold for the Septopert. -/
theorem septopert_hypotheses : ∃ (a : ℝ³) (p q : Fin 3 → ℝ³),
    a = !₂[7, 7, 7] ∧ p = ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7]] ∧ q = ![!₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3]] ∧ Symmetric a p q ∧
    (∃ n : ℝ³, ⟪n, p 0 - a⟫ = 0 ∧ ⟪n, p 1 - a⟫ = 0 ∧ ⟪n, p 2 - a⟫ < 0 ∧ ∀ k, ⟪n, q k - a⟫ < 0) ∧
    (∃ n : ℝ³, ⟪n, p 1 - p 0⟫ = 0 ∧ ⟪n, q 2 - p 0⟫ = 0 ∧ ⟪n, a - p 0⟫ < 0 ∧ ⟪n, p 2 - p 0⟫ < 0 ∧
      ⟪n, q 0 - p 0⟫ < 0 ∧ ⟪n, q 1 - p 0⟫ < 0) ∧
    (∃ n : ℝ³, ⟪n, q 1 - q 0⟫ = 0 ∧ ⟪n, q 2 - q 0⟫ = 0 ∧ ⟪n, a - q 0⟫ < 0 ∧ ∀ k, ⟪n, p k - q 0⟫ < 0) := by
  refine ⟨_, _, _, rfl, rfl, rfl, fun π => ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toAffineIsometryEquiv, ?_, ?_⟩,
    ⟨!₂[0, 0, 1], ?_⟩, ⟨!₂[-1, -1, 2], ?_⟩, ⟨!₂[-1, -1, -1], ?_⟩⟩
  · ext i
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
    have : ∀ j : Fin 3, (!₂[7, 7, 7] : ℝ³) j = 7 := by intro j; fin_cases j <;> rfl
    exact (this _).trans (this _).symm
  · have e1 : ∀ k j : Fin 3, (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7]] : Fin 3 → ℝ³) k j = if j = k then -7 else 7 := by
      intro k j; fin_cases k <;> fin_cases j <;> simp
    have e2 : ∀ k j : Fin 3, (![!₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3]] : Fin 3 → ℝ³) k j = if j = k then 3 else -4 := by
      intro k j; fin_cases k <;> fin_cases j <;> simp
    intro k
    constructor <;> ext i <;>
      simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, e1, e2,
        Equiv.symm_apply_eq]
  · simp [inner3, Fin.forall_fin_succ]; norm_num
  · simp [inner3]; norm_num
  · simp [inner3, Fin.forall_fin_succ]; norm_num

end SymmetricNoperts
