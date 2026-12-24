module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.SeptopertOdd

/-!
# Near the Septopert, a solid is Rupert or has the symmetry of the Septopert

Let `X` be the seven vertices of the Septopert and `x` seven points close to them.

* `exists_aligned`: among all copies of `x` take the one closest to `X`.  Its displacement `e` from `X` is
  small and orthogonal to all infinitesimal rigid motions of `X` (`Balanced`).
* `exists_fam_part`: subtract from `e` its average `f` over the symmetry group.  Then `X + f` has the symmetry
  of `X`, and the rest `d = e - f` is `Balanced` and has average zero (`Transverse`).
* `opens_of_transverse`: every such `d ≠ 0` opens `X`.  Let `s` be a mirror.  The part of `d` that is odd under
  `s` is an infinitesimal rigid motion, or it opens `X` by `OddServed`; the even part does not matter
  (`Opening.add_symmetric`).  In the first case the odd part is zero, since `d` is orthogonal to the rigid
  motions.  If this happens for two mirrors, then `d` is symmetric, so `d` is its own average, which is zero.
* `exists_radius`: the unit vectors `d` of this kind form a compact set, so one radius serves all of them and all
  symmetric solids near `X`.
-/

@[expose] public section

namespace NearSept
open Minimality SymOpen SymReq Finset
open scoped RealInnerProductSpace

/-! ## The best position of a labelled solid -/

section align

theorem inner_cross_swap (ω a b : ℝ³) : ⟪cross ω a, b⟫ = -⟪cross ω b, a⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross_self (ω a : ℝ³) : ⟪cross ω a, a⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem exists_turn_SO3 (ω : ℝ³) (s : ℝ) : ∃ C ∈ SO3, ∀ z, C.toEuclideanLin z =
    z + (2 * s / (1 + s ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2))) • (cross ω z + s • cross ω (cross ω z)) := by
  have hd : 1 + s ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) ≠ 0 := by positivity
  refine ⟨1 + (2 * s / (1 + s ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2))) •
    (crossMatrix ω + s • (crossMatrix ω * crossMatrix ω)), ?_, fun z => ?_⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
    · simp [crossMatrix, Matrix.det_fin_three]
      field_simp
      ring
  · ext i
    fin_cases i <;>
      simp [crossMatrix, cross, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_three] <;> ring

theorem nonpos_of_forall {A B : ℝ} (h : ∀ s > 0, A + s * B ≤ 0) : A ≤ 0 := by
  by_contra hA
  push Not at hA
  have hp : 0 < |B| + 1 := by positivity
  have h1 := h (A / (|B| + 1)) (by positivity)
  have h2 : A + A / (|B| + 1) * B = A * (|B| + 1 + B) / (|B| + 1) := by field_simp
  rw [h2] at h1
  have h3 : 0 < A * (|B| + 1 + B) / (|B| + 1) :=
    div_pos (mul_pos hA (by linarith [neg_abs_le B])) hp
  linarith

variable {ι : Type*} [Fintype ι]

/-- A rotation that maximizes `∑ ⟪R (z i), X i⟫` satisfies the first-order condition. -/
theorem exists_best_rotation (z X : ι → ℝ³) : ∃ R ∈ SO3,
    (∑ i, ⟪z i, X i⟫ ≤ ∑ i, ⟪R.toEuclideanLin (z i), X i⟫) ∧
    ∀ ω, ∑ i, ⟪cross ω (R.toEuclideanLin (z i)), X i⟫ = 0 := by
  have hc : Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ⟪R.toEuclideanLin (z i), X i⟫ := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]
    fun_prop
  obtain ⟨R, hR, hmax⟩ := Robust.isCompact_SO3.exists_isMaxOn ⟨1, one_mem _⟩ hc.continuousOn
  have hle : ∀ ω, ∑ i, ⟪cross ω (R.toEuclideanLin (z i)), X i⟫ ≤ 0 := by
    intro ω
    refine nonpos_of_forall (B := ∑ i, ⟪cross ω (cross ω (R.toEuclideanLin (z i))), X i⟫) fun s hs => ?_
    obtain ⟨C, hC, hCz⟩ := exists_turn_SO3 ω s
    have h1 : ∑ i, ⟪(C * R).toEuclideanLin (z i), X i⟫ ≤ ∑ i, ⟪R.toEuclideanLin (z i), X i⟫ :=
      hmax (mul_mem hC hR)
    have h2 : ∀ i, (C * R).toEuclideanLin (z i) = C.toEuclideanLin (R.toEuclideanLin (z i)) := fun i => by
      ext k; simp [Matrix.mulVec_mulVec]
    simp only [h2, hCz, inner_add_left, real_inner_smul_left, sum_add_distrib, ← mul_sum] at h1
    have h3 : 0 < 2 * s / (1 + s ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2)) := by positivity
    by_contra hcon
    push Not at hcon
    have := mul_pos h3 hcon
    linarith
  refine ⟨R, hR, by simpa using hmax (one_mem SO3), fun ω => le_antisymm (hle ω) ?_⟩
  have h := hle (-ω)
  have e : ∀ y : ℝ³, cross (-ω) y = -cross ω y := fun y => by
    ext k; fin_cases k <;> simp [cross] <;> ring
  simp only [e, inner_neg_left, sum_neg_distrib] at h
  linarith

/-- **The best position.** Among all copies of `x` take one that is closest to `X`.  Its displacement `e`
from `X` is orthogonal to all infinitesimal rigid motions of `X`, and not larger than `x - X`. -/
theorem exists_aligned [Nonempty ι] (x X : ι → ℝ³) : ∃ R ∈ SO3, ∃ t : ℝ³,
    (∑ i, (R.toEuclideanLin (x i) + t - X i) = 0) ∧
    (∀ ω, ∑ i, ⟪cross ω (X i), R.toEuclideanLin (x i) + t - X i⟫ = 0) ∧
    ∑ i, ‖R.toEuclideanLin (x i) + t - X i‖ ^ 2 ≤ ∑ i, ‖x i - X i‖ ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set c : ℝ³ := n⁻¹ • ∑ i, x i with hc
  set m : ℝ³ := n⁻¹ • ∑ i, X i with hm
  have hcs : ∑ i, x i = n • c := by rw [hc, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  have hms : ∑ i, X i = n • m := by rw [hm, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  have hconst : ∀ v : ℝ³, ∑ _i : ι, v = n • v := fun v => by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  obtain ⟨R, hR, hle, hfo⟩ := exists_best_rotation (fun i => x i - c) X
  have hz0 : ∑ i, R.toEuclideanLin (x i - c) = 0 := by
    rw [← map_sum, sum_sub_distrib, hcs, hconst, sub_self, map_zero]
  have he : ∀ i, R.toEuclideanLin (x i) + (m - R.toEuclideanLin c) - X i =
      R.toEuclideanLin (x i - c) - (X i - m) := fun i => by rw [map_sub]; abel
  have hX0 : ∑ i, (X i - m) = 0 := by rw [sum_sub_distrib, hms, hconst, sub_self]
  refine ⟨R, hR, m - R.toEuclideanLin c, ?_, fun ω => ?_, ?_⟩
  · simp only [he]
    rw [sum_sub_distrib, hz0, hX0, sub_zero]
  · simp only [he]
    have h1 : ∀ i, ⟪cross ω (X i), R.toEuclideanLin (x i - c) - (X i - m)⟫ =
        -⟪cross ω (R.toEuclideanLin (x i - c)), X i⟫ + ⟪(crossMatrix ω).toEuclideanLin (X i), m⟫ := fun i => by
      rw [crossMatrix_apply, inner_sub_right, inner_sub_right, inner_cross_self, inner_cross_swap]; ring
    simp only [h1]
    rw [sum_add_distrib, sum_neg_distrib, hfo, ← sum_inner, ← map_sum, hms, map_smul, crossMatrix_apply,
      real_inner_smul_left, inner_cross_self]
    simp
  · simp only [he]
    have hiso : ∀ v : ℝ³, ‖R.toEuclideanLin v‖ = ‖v‖ := fun v => (so3Isometry hR).norm_map v
    have h1 : ∀ i, ‖R.toEuclideanLin (x i - c) - (X i - m)‖ ^ 2 = ‖x i - c‖ ^ 2 + ‖X i - m‖ ^ 2 -
        2 * ⟪R.toEuclideanLin (x i - c), X i⟫ + 2 * ⟪R.toEuclideanLin (x i - c), m⟫ := fun i => by
      rw [norm_sub_sq_real, hiso, inner_sub_right]; ring
    have h2 : ∀ i, ‖x i - X i‖ ^ 2 = ‖x i - c‖ ^ 2 + ‖X i - m‖ ^ 2 - 2 * ⟪x i - c, X i⟫ +
        2 * ⟪x i - c, m⟫ + ‖c - m‖ ^ 2 + 2 * ⟪x i - c, c - m⟫ - 2 * ⟪X i - m, c - m⟫ := fun i => by
      rw [show x i - X i = ((x i - c) - (X i - m)) + (c - m) by abel, norm_add_sq_real, norm_sub_sq_real,
        inner_sub_left (x i - c), inner_sub_right (x i - c) (X i) m]; ring
    have hx0 : ∑ i, (x i - c) = 0 := by rw [sum_sub_distrib, hcs, hconst, sub_self]
    simp only [h1, h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, hz0, hX0, hx0,
      inner_zero_left]
    have h3 : (0 : ℝ) ≤ ∑ _i : ι, ‖c - m‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    linarith

end align

/-! ## The family -/

/-- The solids with the symmetry of the Septopert: five parameters, or three up to similarity. -/
noncomputable def fam (a b c d h : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[a, b, b], !₂[b, a, b], !₂[b, b, a], !₂[c, d, d], !₂[d, c, d], !₂[d, d, c], !₂[h, h, h]]

/-- The set of these solids. -/
def Fam : Set (Fin 7 → ℝ³) := {x | ∃ a b c d h, x = fam a b c d h}

theorem pts_septopert : pts septopert = fam (-7) 7 3 (-4) 7 := by
  funext j; ext k; fin_cases j <;> fin_cases k <;> simp [pts, toR, septopert, fam]

theorem fam_sym12 (a b c d h : ℝ) (j : Fin 7) :
    (permMat ps12).toEuclideanLin (fam a b c d h j) = fam a b c d h (ss12 j) := by
  ext k; rw [permMat_apply]; fin_cases j <;> fin_cases k <;> simp [ps12, ss12, fam]

theorem fam_sym02 (a b c d h : ℝ) (j : Fin 7) :
    (permMat ps02).toEuclideanLin (fam a b c d h j) = fam a b c d h (ss02 j) := by
  ext k; rw [permMat_apply]; fin_cases j <;> fin_cases k <;> simp [ps02, ss02, fam]

/-! ## Odd infinitesimal rigid motions and symmetric displacements -/

/-- Adding an infinitesimal rigid motion that is odd under the mirror does not matter. -/
theorem Served.add_rigid {d v : Fin 7 → ℝ³} (h : Served d) {m n t : ℝ}
    (hv : ∀ j, v j = cross !₂[m, n, n] (pts septopert j) + !₂[0, t, -t]) : Served (d + v) := by
  obtain ⟨w, T, ω, τ, hw, h⟩ := h
  refine ⟨w, T, ω + (2 : ℝ) • !₂[m, n, n], τ + (2 : ℝ) • !₂[0, t, -t], hw, fun i => ?_⟩
  have e : openVel (permMat ps12) ss12 (pts septopert) (d + v) (ω + (2 : ℝ) • !₂[m, n, n])
      (τ + (2 : ℝ) • !₂[0, t, -t]) i = openVel (permMat ps12) ss12 (pts septopert) d ω τ i := by
    ext k
    simp only [openVel, Pi.add_apply, map_add, hv, PiLp.add_apply, PiLp.sub_apply, permMat_apply]
    fin_cases i <;> fin_cases k <;> simp [ps12, ss12, cross, pts, toR, septopert] <;> ring
  rw [e]
  exact h i

theorem Served.add_even {d f : Fin 7 → ℝ³} (h : Served d)
    (hf : ∀ i, (permMat ps12).toEuclideanLin (f i) = f (ss12 i)) : Served (d + f) := by
  obtain ⟨w, T, ω, τ, hw, h⟩ := h
  exact ⟨w, T, ω, τ, hw, h.add_symmetric hf⟩

/-- `d` is orthogonal to the infinitesimal rigid motions of the Septopert, in coordinates. -/
def Balanced (d : Fin 7 → ℝ³) : Prop :=
  (∀ k, ∑ j, d j k = 0) ∧ (∀ k, ∑ j, cross (pts septopert j) (d j) k = 0)

/-- The even part of a displacement. -/
noncomputable def evenPart (d : Fin 7 → ℝ³) : Fin 7 → ℝ³ :=
  fun j => (1 / 2 : ℝ) • (d j + (permMat ps12).toEuclideanLin (d (ss12 j)))

theorem evenPart_sym (d : Fin 7 → ℝ³) (i : Fin 7) :
    (permMat ps12).toEuclideanLin (evenPart d i) = evenPart d (ss12 i) := by
  ext k
  simp only [evenPart, permMat_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;> simp [ps12, ss12] <;> ring

/-- The infinitesimal rigid motions that are odd under the mirror. -/
noncomputable def oddRigid (m n t : ℝ) : Fin 7 → ℝ³ :=
  fun j => cross !₂[m, n, n] (pts septopert j) + !₂[0, t, -t]

/-- Every displacement is the sum of a normalized odd one, an odd rigid motion and an even one. -/
theorem exists_odd_form (d : Fin 7 → ℝ³) :
    ∃ (a b : ℝ³) (m n t : ℝ), d = oddD a b + oddRigid m n t + evenPart d := by
  obtain ⟨n, hn⟩ : ∃ n, 28 * n = (d 6 1 - d 6 2) - (d 0 1 - d 0 2) :=
    ⟨((d 6 1 - d 6 2) - (d 0 1 - d 0 2)) / 28, by ring⟩
  obtain ⟨m, hm⟩ : ∃ m, 22 * m = (d 3 1 - d 3 2) - (d 0 1 - d 0 2) - 20 * n :=
    ⟨((d 3 1 - d 3 2) - (d 0 1 - d 0 2) - 20 * n) / 22, by ring⟩
  obtain ⟨t, ht⟩ : ∃ t, 2 * t = (d 6 1 - d 6 2) - 14 * n + 14 * m :=
    ⟨((d 6 1 - d 6 2) - 14 * n + 14 * m) / 2, by ring⟩
  refine ⟨d 1 - evenPart d 1 - oddRigid m n t 1, d 4 - evenPart d 4 - oddRigid m n t 4, m, n, t, ?_⟩
  funext j; ext k
  simp only [evenPart, oddRigid, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, permMat_apply,
    smul_eq_mul]
  fin_cases j <;> fin_cases k <;>
    simp [ps12, ss12, oddD, cross, pts, toR, septopert, permMat_apply] <;> linarith

/-- A balanced displacement that is even up to a rigid motion is even. -/
theorem even_of_rigid {d : Fin 7 → ℝ³} (hd : Balanced d) {m n t : ℝ}
    (h : d = oddRigid m n t + evenPart d) (j : Fin 7) (k : Fin 3) : d (ss12 j) k = d j (ps12 k) := by
  have hc : ∀ j k, d j k = oddRigid m n t j k + evenPart d j k := fun j k => by
    conv_lhs => rw [h]
    rfl
  obtain ⟨h1, h2⟩ := hd
  have c01 := hc 0 1
  have c10 := hc 1 0
  have c11 := hc 1 1
  have c12 := hc 1 2
  have c31 := hc 3 1
  have c40 := hc 4 0
  have c41 := hc 4 1
  have c42 := hc 4 2
  have c61 := hc 6 1
  have s0 := h1 0
  have s1 := h1 1
  have s2 := h1 2
  have r0 := h2 0
  have r1 := h2 1
  have r2 := h2 2
  clear h hc h1 h2
  simp [oddRigid, evenPart, permMat_apply, ps12, ss12, cross, pts, toR, septopert] at c01 c10 c11 c12 c31 c40 c41 c42 c61
  simp [Fin.sum_univ_succ, cross, pts, toR, septopert] at s0 s1 s2 r0 r1 r2
  have m0 : m = 0 := by linarith
  have n0 : n = 0 := by linarith
  have t0 : t = 0 := by linarith
  subst m0 n0 t0
  clear s0 s1 s2 r0 r1 r2
  fin_cases j <;> fin_cases k <;> simp [ps12, ss12] <;> linarith

/-- An orthogonal displacement opens the Septopert at the mirror `ps12`, or it is symmetric. -/
theorem served_or_even (hO : OddServed) {d : Fin 7 → ℝ³} (hd : Balanced d) :
    Served d ∨ ∀ j k, d (ss12 j) k = d j (ps12 k) := by
  obtain ⟨a, b, m, n, t, h⟩ := exists_odd_form d
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · left
    rw [h]
    exact ((hO a b hab).add_rigid fun j => rfl).add_even (evenPart_sym d)
  · push Not at hab
    refine Or.inr (even_of_rigid hd (m := m) (n := n) (t := t) ?_)
    have h0 : oddD 0 0 = 0 := by
      funext j; ext k; fin_cases j <;> fin_cases k <;> simp [oddD]
    rwa [hab.1, hab.2, h0, zero_add] at h

/-! ## The 3-fold rotation -/

/-- The displacement `d`, turned by the 3-fold rotation. -/
noncomputable def rot (d : Fin 7 → ℝ³) : Fin 7 → ℝ³ := fun j => (permMat pr).toEuclideanLin (d (sr2 j))

theorem rot_rot_rot (d : Fin 7 → ℝ³) : rot (rot (rot d)) = d := by
  funext j; ext k
  simp only [rot, permMat_apply]
  fin_cases j <;> fin_cases k <;> rfl

theorem Balanced.rot {d : Fin 7 → ℝ³} (h : Balanced d) : Balanced (rot d) := by
  obtain ⟨h1, h2⟩ := h
  have s0 := h1 0; have s1 := h1 1; have s2 := h1 2
  have r0 := h2 0; have r1 := h2 1; have r2 := h2 2
  simp [Fin.sum_univ_succ, cross, pts, toR, septopert] at s0 s1 s2 r0 r1 r2
  constructor <;> intro k <;> fin_cases k <;>
    simp [Fin.sum_univ_succ, cross, pts, toR, septopert, NearSept.rot, permMat_apply, pr, sr2] <;> linarith

theorem cross_pr (a b : ℝ³) : cross ((permMat pr).toEuclideanLin a) ((permMat pr).toEuclideanLin b) =
    (permMat pr).toEuclideanLin (cross a b) := by
  ext k; rw [permMat_apply]; fin_cases k <;> simp [cross, permMat_apply, pr]

theorem inner_pr (a b : ℝ³) : ⟪(permMat pr).toEuclideanLin a, (permMat pr).toEuclideanLin b⟫ = ⟪a, b⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, permMat_apply]; simp [pr]; ring

theorem det3_pr (a b c : ℝ³) : det3 ((permMat pr).toEuclideanLin a) ((permMat pr).toEuclideanLin b)
    ((permMat pr).toEuclideanLin c) = det3 a b c := by rw [det3, cross_pr, inner_pr, det3]

theorem pts_sr (j : Fin 7) : pts septopert (sr j) = (permMat pr).toEuclideanLin (pts septopert j) := by
  ext k; rw [permMat_apply]; fin_cases j <;> fin_cases k <;> simp [pts, toR, septopert, sr, pr]

/-- The rotation carries an opening at the mirror `ps12` to an opening at the mirror `ps02`. -/
theorem opening_rot {w : ℝ³} {T : Fin 7 → Fin 3 → Fin 7} {d : Fin 7 → ℝ³} {ω τ : ℝ³}
    (h : Opening (permMat ps12) ss12 w T (pts septopert) d ω τ) :
    Opening (permMat ps02) ss02 ((permMat pr).toEuclideanLin w) (fun i m => sr (T (sr2 i) m))
      (pts septopert) (rot d) ((permMat pr).toEuclideanLin ω) ((permMat pr).toEuclideanLin τ) := by
  have hs : ∀ i, sr2 (ss02 i) = ss12 (sr2 i) := by decide
  have hs' : ∀ i, ss02 i = sr (ss12 (sr2 i)) := by decide
  have hv : ∀ i, openVel (permMat ps02) ss02 (pts septopert) (rot d) ((permMat pr).toEuclideanLin ω)
      ((permMat pr).toEuclideanLin τ) i =
      (permMat pr).toEuclideanLin (openVel (permMat ps12) ss12 (pts septopert) d ω τ (sr2 i)) := fun i => by
    have hc : ∀ q : ℝ³, (permMat ps02).toEuclideanLin ((permMat pr).toEuclideanLin q) =
        (permMat pr).toEuclideanLin ((permMat ps12).toEuclideanLin q) := fun q => by
      ext k; simp only [permMat_apply]; fin_cases k <;> rfl
    simp only [openVel, rot, map_add, map_sub, ← cross_pr, ← pts_sr, hc, hs, ← hs']
  have hinj : ∀ a b, sr a = sr b ↔ a = b := by decide
  have hL : ∀ v c a b, LeftOf (pts septopert) w v c a b → LeftOf (pts septopert)
      ((permMat pr).toEuclideanLin w) ((permMat pr).toEuclideanLin v) (sr c) (sr a) (sr b) :=
    fun v c a b h => by simpa only [LeftOf, pts_sr, ← map_sub, det3_pr, hinj] using h
  intro i
  obtain ⟨h0, h1, h2, h3⟩ := h (sr2 i)
  rw [hv, hs']
  refine ⟨?_, hL _ _ _ _ h1, hL _ _ _ _ h2, hL _ _ _ _ h3⟩
  simpa only [pts_sr, ← map_sub, det3_pr] using h0

theorem Served.opens {d : Fin 7 → ℝ³} (h : Served d) : Opens Fam (pts septopert) d := by
  obtain ⟨w, T, ω, τ, hw, h⟩ := h
  refine ⟨_, permMat_orth (by decide), ss12, w, T, ω, τ, hw, ?_, h⟩
  rintro _ ⟨a, b, c, d, h, rfl⟩ i
  exact fam_sym12 ..

theorem Served.opens_rot {d : Fin 7 → ℝ³} (h : Served d) : Opens Fam (pts septopert) (rot d) := by
  obtain ⟨w, T, ω, τ, hw, h⟩ := h
  refine ⟨_, permMat_orth (by decide), ss02, _, _, _, _, ?_, ?_, opening_rot h⟩
  · intro h0
    refine hw ?_
    have e : ∀ k, (permMat pr).toEuclideanLin w k = 0 := fun k => by rw [h0]; rfl
    simp only [permMat_apply] at e
    ext k
    fin_cases k
    exacts [e 1, e 2, e 0]
  · rintro _ ⟨a, b, c, d, h, rfl⟩ i
    exact fam_sym02 ..

/-! ## All transverse displacements open -/

/-- The five averages of `d` over the symmetry group vanish. -/
def Transverse (d : Fin 7 → ℝ³) : Prop :=
  d 0 0 + d 1 1 + d 2 2 = 0 ∧ d 0 1 + d 0 2 + d 1 0 + d 1 2 + d 2 0 + d 2 1 = 0 ∧
  d 3 0 + d 4 1 + d 5 2 = 0 ∧ d 3 1 + d 3 2 + d 4 0 + d 4 2 + d 5 0 + d 5 1 = 0 ∧
  d 6 0 + d 6 1 + d 6 2 = 0

/-- A displacement that is invariant under two mirrors and has no average is zero. -/
theorem eq_zero_of_even {d : Fin 7 → ℝ³} (h1 : ∀ j k, d (ss12 j) k = d j (ps12 k))
    (h2 : ∀ j k, rot (rot d) (ss12 j) k = rot (rot d) j (ps12 k)) (ht : Transverse d) : d = 0 := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  have a01 := h1 0 1
  have a10 := h1 1 0
  have a11 := h1 1 1
  have a12 := h1 1 2
  have a31 := h1 3 1
  have a40 := h1 4 0
  have a41 := h1 4 1
  have a42 := h1 4 2
  have a61 := h1 6 1
  have b01 := h2 0 1
  have b10 := h2 1 0
  have b11 := h2 1 1
  have b12 := h2 1 2
  have b31 := h2 3 1
  have b40 := h2 4 0
  have b41 := h2 4 1
  have b42 := h2 4 2
  have b61 := h2 6 1
  simp [ss12, ps12] at a01 a10 a11 a12 a31 a40 a41 a42 a61
  simp [rot, permMat_apply, ss12, ps12, sr2, pr] at b01 b10 b11 b12 b31 b40 b41 b42 b61
  funext j; ext k
  fin_cases j <;> fin_cases k <;> simp <;> linarith

theorem opens_of_transverse (hO : OddServed) {d : Fin 7 → ℝ³} (hb : Balanced d) (ht : Transverse d)
    (h0 : d ≠ 0) : Opens Fam (pts septopert) d := by
  rcases served_or_even hO hb with h | h1
  · exact h.opens
  rcases served_or_even hO hb.rot.rot with h | h2
  · have := h.opens_rot
    rwa [rot_rot_rot] at this
  · exact absurd (eq_zero_of_even h1 h2 ht) h0

theorem isClosed_balanced : IsClosed {d | Balanced d} := by
  have e : {d | Balanced d} = (⋂ k, {d : Fin 7 → ℝ³ | ∑ j, d j k = 0}) ∩
      ⋂ k, {d | ∑ j, cross (pts septopert j) (d j) k = 0} := by
    ext d; simp [Balanced]
  rw [e]
  refine (isClosed_iInter fun k => ?_).inter (isClosed_iInter fun k => ?_)
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine isClosed_eq (continuous_finsetSum _ fun j _ => ?_) continuous_const
    exact (PiLp.continuous_apply 2 _ k).comp (continuous_const.cross3 (continuous_apply j))

theorem isClosed_transverse : IsClosed {d | Transverse d} := by
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))) <;>
    exact isClosed_eq (by fun_prop) continuous_const

/-- **A common radius.** A member of the family near the Septopert, moved a little in a transverse direction,
is Rupert. -/
theorem exists_radius (hO : OddServed) : ∃ r > 0, ∀ x ∈ Fam, dist x (pts septopert) < r →
    ∀ d, Balanced d → Transverse d → d ≠ 0 → ‖d‖ < r → IsRupert (univ.image (x + d)) := by
  have hK : IsCompact (Metric.sphere (0 : Fin 7 → ℝ³) 1 ∩ {d | Balanced d ∧ Transverse d}) :=
    (isCompact_sphere _ _).inter_right (isClosed_balanced.and isClosed_transverse)
  obtain ⟨r, hr, H⟩ := exists_radius_of_openings (F := Fam) (x₀ := pts septopert) hK (by
    rintro d ⟨hd, hb, ht⟩
    refine opens_of_transverse hO hb ht fun e => ?_
    rw [mem_sphere_zero_iff_norm, e, norm_zero] at hd
    exact zero_ne_one hd)
  refine ⟨r, hr, fun x hx hxr d hb ht h0 hdr => ?_⟩
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr h0
  have := H x hx hxr ‖d‖ hpos hdr (‖d‖⁻¹ • d) ⟨by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'], ⟨?_, ?_⟩, ?_⟩
  · rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this
  · intro k
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ← mul_sum, hb.1 k, mul_zero]
  · intro k
    have e : ∀ j, cross (pts septopert j) ((‖d‖⁻¹ • d) j) k = ‖d‖⁻¹ * cross (pts septopert j) (d j) k :=
      fun j => by
        simp only [Pi.smul_apply]
        fin_cases k <;> simp [cross] <;> ring
    simp only [e, ← mul_sum, hb.2 k, mul_zero]
  · obtain ⟨t0, t1, t2, t3, t4⟩ := ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ← mul_add] <;>
      simp only [*, mul_zero]

/-! ## The theorem -/

theorem norm_le_of_coord {v : ℝ³} {c : ℝ} (h : ∀ k, |v k| ≤ c) : ‖v‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [h 0, h 1, h 2, abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]

/-- The part of a displacement in the family: the averages over the symmetry group. -/
theorem exists_fam_part {e : Fin 7 → ℝ³} (hB : Balanced e) {q : ℝ} (hq : ∀ j k, |e j k| ≤ q) :
    ∃ a b c d h : ℝ, (∀ j k, |fam a b c d h j k| ≤ q) ∧ Balanced (e - fam a b c d h) ∧
      Transverse (e - fam a b c d h) := by
  have hE := fun j k => abs_le.mp (hq j k)
  obtain ⟨a, ha⟩ : ∃ a, 3 * a = e 0 0 + e 1 1 + e 2 2 := ⟨(e 0 0 + e 1 1 + e 2 2) / 3, by ring⟩
  obtain ⟨b, hb⟩ : ∃ b, 6 * b = e 0 1 + e 0 2 + e 1 0 + e 1 2 + e 2 0 + e 2 1 := ⟨(e 0 1 + e 0 2 + e 1 0 + e 1 2 + e 2 0 + e 2 1) / 6, by ring⟩
  obtain ⟨c, hc⟩ : ∃ c, 3 * c = e 3 0 + e 4 1 + e 5 2 := ⟨(e 3 0 + e 4 1 + e 5 2) / 3, by ring⟩
  obtain ⟨d, hd⟩ : ∃ d, 6 * d = e 3 1 + e 3 2 + e 4 0 + e 4 2 + e 5 0 + e 5 1 := ⟨(e 3 1 + e 3 2 + e 4 0 + e 4 2 + e 5 0 + e 5 1) / 6, by ring⟩
  obtain ⟨h, hh⟩ : ∃ h, 3 * h = e 6 0 + e 6 1 + e 6 2 := ⟨(e 6 0 + e 6 1 + e 6 2) / 3, by ring⟩
  have ba : |a| ≤ q := by
    rw [abs_le]
    constructor
    · linarith [(hE 0 0).1, (hE 1 1).1, (hE 2 2).1]
    · linarith [(hE 0 0).2, (hE 1 1).2, (hE 2 2).2]
  have bb : |b| ≤ q := by
    rw [abs_le]
    constructor
    · linarith [(hE 0 1).1, (hE 0 2).1, (hE 1 0).1, (hE 1 2).1, (hE 2 0).1, (hE 2 1).1]
    · linarith [(hE 0 1).2, (hE 0 2).2, (hE 1 0).2, (hE 1 2).2, (hE 2 0).2, (hE 2 1).2]
  have bc : |c| ≤ q := by
    rw [abs_le]
    constructor
    · linarith [(hE 3 0).1, (hE 4 1).1, (hE 5 2).1]
    · linarith [(hE 3 0).2, (hE 4 1).2, (hE 5 2).2]
  have bd : |d| ≤ q := by
    rw [abs_le]
    constructor
    · linarith [(hE 3 1).1, (hE 3 2).1, (hE 4 0).1, (hE 4 2).1, (hE 5 0).1, (hE 5 1).1]
    · linarith [(hE 3 1).2, (hE 3 2).2, (hE 4 0).2, (hE 4 2).2, (hE 5 0).2, (hE 5 1).2]
  have bh : |h| ≤ q := by
    rw [abs_le]
    constructor
    · linarith [(hE 6 0).1, (hE 6 1).1, (hE 6 2).1]
    · linarith [(hE 6 0).2, (hE 6 1).2, (hE 6 2).2]
  refine ⟨a, b, c, d, h, fun j k => ?_, ?_, ?_⟩
  · fin_cases j <;> fin_cases k <;> simpa [fam]
  · obtain ⟨h1, h2⟩ := hB
    have s0 := h1 0; have s1 := h1 1; have s2 := h1 2
    have r0 := h2 0; have r1 := h2 1; have r2 := h2 2
    simp [Fin.sum_univ_succ, cross, pts, toR, septopert] at s0 s1 s2 r0 r1 r2
    constructor <;> intro k <;> fin_cases k <;>
      simp [Fin.sum_univ_succ, cross, pts, toR, septopert, fam] <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [fam] <;> linarith

/-- **Near the Septopert** every solid is Rupert or a copy of a member of the family; the vertices of
the copy are in the same order. -/
theorem near_septopert (hO : OddServed) : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 7 → ℝ³,
    (∀ i, ‖x i - pts septopert i‖ < ε) → IsRupert (univ.image x) ∨
      ∃ (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³) (a b c d h : ℝ), ∀ i, g (x i) = fam a b c d h i := by
  obtain ⟨r, hr, H⟩ := exists_radius hO
  refine ⟨r / 13, by positivity, fun x hx => ?_⟩
  obtain ⟨R, hR, t, hs, hm, hle⟩ := exists_aligned x (pts septopert)
  set e : Fin 7 → ℝ³ := fun i => R.toEuclideanLin (x i) + t - pts septopert i with he
  have hsmall : ∀ j k, |e j k| ≤ 3 * (r / 13) := by
    intro j k
    have h1 : ‖e j‖ ^ 2 ≤ ∑ i, ‖e i‖ ^ 2 :=
      single_le_sum (f := fun i => ‖e i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
    have h2 : ∑ i, ‖x i - pts septopert i‖ ^ 2 ≤ ∑ _i : Fin 7, (r / 13) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i).le 2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ‖e j‖ ^ 2 ≤ (3 * (r / 13)) ^ 2 := by
      have := h1.trans (hle.trans h2)
      push_cast at this
      nlinarith [sq_nonneg (r / 13)]
    exact (PiLp.norm_apply_le (e j) k).trans (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have hB : Balanced e := by
    constructor
    · intro k
      have := congrArg (fun v : ℝ³ => v k) hs
      simpa [e] using this
    · have h0 := hm !₂[1, 0, 0]
      have h1 := hm !₂[0, 1, 0]
      have h2 := hm !₂[0, 0, 1]
      have key : ∀ ω y z : ℝ³, ⟪cross ω y, z⟫ = ω 0 * cross y z 0 + ω 1 * cross y z 1 + ω 2 * cross y z 2 :=
        fun ω y z => by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      simp only [key] at h0 h1 h2
      intro k
      fin_cases k
      · simpa using h0
      · simpa using h1
      · simpa using h2
  obtain ⟨a, b, c, d, h, hfs, hBd, hTd⟩ := exists_fam_part hB hsmall
  have hq : pts septopert + fam a b c d h = fam (-7 + a) (7 + b) (3 + c) (-4 + d) (7 + h) := by
    rw [pts_septopert]
    funext j; ext k; fin_cases j <;> fin_cases k <;> simp [fam]
  have hsum : ∀ i, R.toEuclideanLin (x i) + t =
      (pts septopert + fam a b c d h + (e - fam a b c d h)) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply, he]; abel
  by_cases h0 : e - fam a b c d h = 0
  · right
    refine ⟨(so3Isometry hR).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ t),
      -7 + a, 7 + b, 3 + c, -4 + d, 7 + h, fun i => ?_⟩
    have := hsum i
    rw [h0, add_zero, hq] at this
    rw [← this, add_comm]
    rfl
  left
  have hrup : IsRupert (univ.image (pts septopert + fam a b c d h + (e - fam a b c d h))) := by
    refine H _ ⟨_, _, _, _, _, hq⟩ ?_ _ ?_ ?_ h0 ?_
    · rw [dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr]
      intro j
      exact (norm_le_of_coord (hfs j)).trans_lt (by linarith)
    · exact hBd
    · exact hTd
    · rw [pi_norm_lt_iff hr]
      intro j
      refine (norm_le_of_coord (c := 6 * (r / 13)) fun k => ?_).trans_lt (by linarith)
      have := abs_sub (e j k) (fam a b c d h j k)
      simp only [Pi.sub_apply, PiLp.sub_apply]
      linarith [hsmall j k, hfs j k]
  refine isRupert_of_isRupert_image_rotation R hR _ (isRupert_of_isRupert_image_add t _ ?_)
  convert hrup using 1
  rw [image_image, image_image]
  refine image_congr fun i _ => ?_
  rw [← hsum i, add_comm]
  rfl

/-- Every permutation of the coordinates permutes the points of a member of the family. -/
theorem fam_perm (a b c d h : ℝ) (π : Equiv.Perm (Fin 3)) (i : Fin 7) :
    ∃ j, ∀ k, fam a b c d h i (π k) = fam a b c d h j k := by
  have h1 : ∀ m k, fam a b c d h (![0, 1, 2] m) k = if k = m then a else b := by
    intro m k; fin_cases m <;> fin_cases k <;> simp [fam]
  have h2 : ∀ m k, fam a b c d h (![3, 4, 5] m) k = if k = m then c else d := by
    intro m k; fin_cases m <;> fin_cases k <;> simp [fam]
  have h3 : ∀ k, fam a b c d h 6 k = h := by intro k; fin_cases k <;> simp [fam]
  have hi : (∃ m, i = ![0, 1, 2] m) ∨ (∃ m, i = ![3, 4, 5] m) ∨ i = 6 := by revert i; decide
  rcases hi with ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl
  · exact ⟨![0, 1, 2] (π.symm m), fun k => by simp only [h1, Equiv.eq_symm_apply]⟩
  · exact ⟨![3, 4, 5] (π.symm m), fun k => by simp only [h2, Equiv.eq_symm_apply]⟩
  · exact ⟨6, fun k => by simp only [h3]⟩

end NearSept

namespace MinimalityExtra

theorem septopertIsLocallyUnique_of_oddServed (hO : NearSept.OddServed) : SeptopertIsLocallyUnique := by
  obtain ⟨ε, hε, H⟩ := NearSept.near_septopert hO
  have e : SymReq.pts SymReq.septopert = ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4],
      !₂[-4, 3, -4], !₂[-4, -4, 3], !₂[7, 7, 7]] := by
    funext j; fin_cases j <;> simp [SymReq.pts, SymReq.toR, SymReq.septopert]
  rw [e] at H
  refine ⟨ε, hε, fun w hw => ?_⟩
  rcases H w hw with h | ⟨g, a, b, c, d, h, hg⟩
  · left; convert h
  · refine Or.inr ⟨g, fun π i => ?_⟩
    obtain ⟨j, hj⟩ := NearSept.fam_perm a b c d h π i
    exact ⟨j, fun k => by rw [hg, hg, hj]⟩

end MinimalityExtra
