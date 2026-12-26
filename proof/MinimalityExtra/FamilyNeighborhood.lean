module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.FamilyCubeBounds
public import MinimalityExtra.FamilyDomain

/-!
# The size of the neighborhoods in which only the family can have Noperts

A solid `P` is given whose vertices are within `ε` of a solid `K` of the family.

* `exists_align`: a small rotation turns the plane of three vertices into the mirror plane.  After it, the vertices 0, 3 and 6 of
  `P` lie in the mirror plane of `K`, and all vertices are within `e` of `K`, where `e` is about `7 ε` (`alignOK`).
* `rupert_or_mirror`: now the odd part of `P` is a displacement of the vertices 1, 2, 4 and 5.  If it is 0, `P` has the mirror.  If not,
  `HalfOpensWithin` and `Bound.isRupert_of_bounds` give a passage.
* `exists_symmetry`: two mirrors give the symmetry of a triangular pyramid.
* `near_of_halfOpensWithin`: the result for one solid.  Then the two theorems of `MinimalityExtra.lean`, if all solids of the 49 cubes satisfy
  `HalfOpensWithin 800`.  `SeptopertFamilyWithin` proves this.
-/

@[expose] public section

namespace NearSept.Near
open Minimality SymOpen SymReq Finset NearSept.Bound NearSept.Cube
open scoped RealInnerProductSpace

/-! ## Alignment -/

theorem exists_align {n N : ℝ³} (hn : ‖n‖ = 1) (hc : 0 < ⟪n, N⟫) : ∃ R ∈ SO3, (∀ v, ⟪N, v⟫ = 0 → ⟪n, R.toEuclideanLin v⟫ = 0) ∧
    ∀ v, ‖R.toEuclideanLin v - v‖ ≤ ‖cross n N‖ / ⟪n, N⟫ * ‖v‖ := by
  set c := ⟪n, N⟫ with hcd
  set s := ‖N‖ + c with hs
  have hcN : c ≤ ‖N‖ := by have := real_inner_le_norm n N; rwa [hn, one_mul] at this
  have hs0 : 0 < s := by linarith
  set z : ℝ³ := s⁻¹ • cross N n with hz
  obtain ⟨R, hR, h⟩ := exists_half_turn z
  have hnn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have := nq_eq n; rw [hn, one_pow] at this; exact this
  have hNN : N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 = ‖N‖ ^ 2 := nq_eq N
  have hcc : n 0 * N 0 + n 1 * N 1 + n 2 * N 2 = c := by
    rw [hcd]; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hq : nq (cross N n) = ‖N‖ ^ 2 - c ^ 2 := by
    have : nq (cross N n) = (N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) - (n 0 * N 0 + n 1 * N 1 + n 2 * N 2) ^ 2 := by
      simp [nq, cross]; ring
    rw [this, hnn, hNN, hcc]; ring
  have hqz : nq z = s⁻¹ ^ 2 * (‖N‖ ^ 2 - c ^ 2) := by rw [← hq, hz]; simp [nq]; ring_nf
  have hk : 0 < 1 + nq z := by unfold nq; positivity
  refine ⟨R, hR, fun v hv => ?_, fun v => ?_⟩
  · have e1 : ⟪n, ev z v + (2 : ℝ) • cross z v⟫ = (1 - nq z) * ⟪n, v⟫ + 2 * ⟪z, v⟫ * ⟪n, z⟫ + 2 * ⟪cross n z, v⟫ := by
      simp [ev, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have e2 : ⟪n, z⟫ = 0 := by
      rw [hz, inner_smul_right]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; right; ring
    have e3 : ⟪cross n z, v⟫ = s⁻¹ * ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * ⟪N, v⟫ - (n 0 * N 0 + n 1 * N 1 + n 2 * N 2) * ⟪n, v⟫) := by
      rw [hz]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [h, inner_smul_right, e1, e2, e3, hv, hcc, hqz]
    have : (1 - s⁻¹ ^ 2 * (‖N‖ ^ 2 - c ^ 2)) = 2 * s⁻¹ * c := by
      field_simp; rw [hs]; ring
    rw [this]; ring
  · have e1 : R.toEuclideanLin v - v = (2 * (1 + nq z)⁻¹) • (cross z v + cross z (cross z v)) := by
      rw [h]
      have e2 : ev z v + (2 : ℝ) • cross z v = (1 + nq z) • v + (2 : ℝ) • (cross z v + cross z (cross z v)) := by
        ext k; fin_cases k <;> simp [ev, nq, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
      rw [e2, smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul, add_sub_cancel_left, smul_smul, mul_comm]
    have e3 : ‖cross z v + cross z (cross z v)‖ ^ 2 = (1 + nq z) * ‖cross z v‖ ^ 2 := by
      rw [← nq_eq, ← nq_eq]; simp [nq, cross]; ring
    have h1 : ‖R.toEuclideanLin v - v‖ ≤ 2 * ‖cross z v‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [e1, norm_smul, mul_pow, e3, Real.norm_eq_abs, sq_abs]
      have h2 : (2 * (1 + nq z)⁻¹) ^ 2 * ((1 + nq z) * ‖cross z v‖ ^ 2) = (1 + nq z)⁻¹ * (4 * ‖cross z v‖ ^ 2) := by
        field_simp; ring
      rw [h2]
      have h3 : (1 + nq z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by unfold nq; linarith only [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)])
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * ‖cross z v‖ ^ 2 by positivity)
      linarith
    have h4 : ‖z‖ = s⁻¹ * ‖cross n N‖ := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
      congr 1
      rw [← norm_neg]; congr 1
      ext k; fin_cases k <;> simp [cross] <;> ring
    have h5 : 2 * s⁻¹ ≤ c⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs0, inv_mul_eq_div, le_div_iff₀ hc]; linarith
    calc _ ≤ 2 * (‖z‖ * ‖v‖) := h1.trans (mul_le_mul_of_nonneg_left (norm_cross_le _ _) (by norm_num))
      _ = 2 * s⁻¹ * (‖cross n N‖ * ‖v‖) := by rw [h4]; ring
      _ ≤ c⁻¹ * (‖cross n N‖ * ‖v‖) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring

/-- `(c - a) (b - h) + (d - b) (h - a)`; it is not 0 if the vertices 0, 3 and 6 are not on a line. -/
def spreadQ (M : SolidFamily) : Quadratic :=
  (⟨M.c.sub M.a, M.d.sub M.b, ⟨0, 0, 0, 0⟩⟩ : AffineVec).dot ⟨M.b.sub M.h, M.h.sub M.a, ⟨0, 0, 0, 0⟩⟩

/-- The numbers of a cube that the alignment needs: within `ε` before, within `e` after it. -/
def alignOK (ε e : Nat) (M : SolidFamily) : Bool :=
  let A := (edge M 6 0).lenBound
  let B := (edge M 6 3).lenBound
  let D := 2 * ε * (A + B) + 4 * ε * ε
  let G : Int := 1414 * (spreadQ M).lowerBound - 1000 * D
  let F := edge M 0 1
  let U := edge M 6 0
  decide (0 < G) && decide (2 * ε ≤ e) &&
  (List.finRange 7).all (fun c => decide ((M.vertex c).lenBound ≤ 140000000) &&
    decide ((((edge M 6 c).lenBound + 2 * ε : Nat) : Int) * (1000 * D) ≤ (e - 2 * ε) * G)) &&
  decide ((2 * ε : Int) < F.x.p - F.x.q.natAbs - F.x.r.natAbs - F.x.s.natAbs) &&
  decide ((6 * ε : Int) < (U.x.p + 2 * U.y.p) - (U.x.q + 2 * U.y.q).natAbs - (U.x.r + 2 * U.y.r).natAbs - (U.x.s + 2 * U.y.s).natAbs)

theorem alignOK_cubeCenters : ∀ c ∈ cubeCenters, alignOK 120 800 (familyCube c) = true := by decide +kernel

theorem AffineFn.lowerBound_le (u : AffineFn) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    ((u.p - u.q.natAbs - u.r.natAbs - u.s.natAbs : ℤ) : ℝ) ≤ u.eval t := by
  unfold AffineFn.eval
  simp only [Int.cast_sub]
  linarith [neg_natAbs_le u.q (ht 0), neg_natAbs_le u.r (ht 1), neg_natAbs_le u.s (ht 2)]

/-- The normal of the mirror plane. -/
noncomputable def nn : ℝ³ := !₂[0, (√2)⁻¹, -(√2)⁻¹]

theorem norm_nn : ‖nn‖ = 1 := by
  have h : ‖nn‖ ^ 2 = 1 := by
    rw [← nq_eq]; simp only [nq, nn]; simp; norm_num
  nlinarith [norm_nonneg nn]

theorem inner_nn (v : ℝ³) : ⟪nn, v⟫ = (√2)⁻¹ * (v 1 - v 2) := by
  simp [nn, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The alignment. -/
structure Aligned (K P : Fin 7 → ℝ³) (e : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  rot : R ∈ SO3
  plane : ∀ i, i = 0 ∨ i = 3 ∨ i = 6 → (R.toEuclideanLin (P i - P 6) + K 6) 1 = (R.toEuclideanLin (P i - P 6) + K 6) 2
  near : ∀ i, ‖R.toEuclideanLin (P i - P 6) + K 6 - K i‖ ≤ e

theorem exists_aligned_of {ε e : ℕ} {M : SolidFamily} (h : alignOK ε e M = true) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) {P : Fin 7 → ℝ³}
    (hP : ∀ i, ‖P i - M.solid t i‖ ≤ ε) : ∃ R, Aligned (M.solid t) P e R := by
  simp only [alignOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hG, he⟩, hc⟩, -⟩, -⟩ := h
  set K := M.solid t with hK
  have nA : ‖K 0 - K 6‖ ≤ (edge M 6 0).lenBound := by rw [hK, ← eval_edge]; exact AffineVec.norm_eval_le _ ht
  have nB : ‖K 3 - K 6‖ ≤ (edge M 6 3).lenBound := by rw [hK, ← eval_edge]; exact AffineVec.norm_eval_le _ ht
  set A := (edge M 6 0).lenBound
  set B := (edge M 6 3).lenBound
  set D := 2 * ε * (A + B) + 4 * ε * ε with hD
  have hd : ∀ i, ‖(P i - P 6) - (K i - K 6)‖ ≤ 2 * ε := fun i => by
    have e1 : (P i - P 6) - (K i - K 6) = (P i - K i) - (P 6 - K 6) := by abel
    rw [e1]; exact (norm_sub_le _ _).trans (by linarith [hP i, hP 6])
  let N := cross (P 0 - P 6) (P 3 - P 6)
  let N₀ := cross (K 0 - K 6) (K 3 - K 6)
  have hN : ‖N - N₀‖ ≤ D := by
    have e1 : N - N₀ = cross (K 0 - K 6) ((P 3 - P 6) - (K 3 - K 6)) + cross ((P 0 - P 6) - (K 0 - K 6)) (K 3 - K 6) +
        cross ((P 0 - P 6) - (K 0 - K 6)) ((P 3 - P 6) - (K 3 - K 6)) := by
      ext k; fin_cases k <;> simp [N, N₀, cross] <;> ring
    have h1 := (norm_cross_le (K 0 - K 6) ((P 3 - P 6) - (K 3 - K 6))).trans (mul_le_mul nA (hd 3) (norm_nonneg _) (by positivity))
    have h2 := (norm_cross_le ((P 0 - P 6) - (K 0 - K 6)) (K 3 - K 6)).trans (mul_le_mul (hd 0) nB (norm_nonneg _) (by positivity))
    have h3 := (norm_cross_le ((P 0 - P 6) - (K 0 - K 6)) ((P 3 - P 6) - (K 3 - K 6))).trans
      (mul_le_mul (hd 0) (hd 3) (norm_nonneg _) (by positivity))
    rw [e1, hD]; push_cast
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans (by linarith))
  have hg : ((spreadQ M).lowerBound : ℝ) ≤ (spreadQ M).eval t := Quadratic.lowerBound_le _ ht
  set g := (spreadQ M).eval t with hgd
  have r2 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hN₀ : N₀ = (√2 * g) • nn := by
    have e0 : g = (M.b.eval t - M.h.eval t) * (M.c.eval t - M.h.eval t) - (M.a.eval t - M.h.eval t) * (M.d.eval t - M.h.eval t) := by
      rw [hgd, spreadQ, AffineVec.dot_eval]
      simp only [AffineFn.sub, AffineFn.eval]; push_cast; ring
    have e1 : √2 * g * (√2)⁻¹ = g := by field_simp
    ext k
    fin_cases k <;> simp only [N₀, hK, SolidFamily.solid_eq, nn] <;> simp [fam, cross, e1] <;> rw [e0]
    ring
  have hG' : (0 : ℝ) < 1414 * ((spreadQ M).lowerBound : ℝ) - 1000 * D := by exact_mod_cast hG
  have hlow : (0 : ℝ) < (spreadQ M).lowerBound := by
    have : (0 : ℝ) ≤ D := by positivity
    linarith
  have s2 : (1.414 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hin : 1.414 * ((spreadQ M).lowerBound : ℝ) - D ≤ ⟪nn, N⟫ := by
    have e1 : ⟪nn, N⟫ = √2 * g + ⟪nn, N - N₀⟫ := by
      rw [inner_sub_right, hN₀, inner_smul_right, real_inner_self_eq_norm_sq, norm_nn]; ring
    have h1 := (abs_le.mp (abs_real_inner_le_norm nn (N - N₀))).1
    rw [norm_nn, one_mul] at h1
    have h2 := mul_le_mul s2 hg hlow.le (by positivity)
    rw [e1]; linarith only [hN, h1, h2]
  have hpos : 0 < ⟪nn, N⟫ := by linarith only [hG', hin]
  have hcr : ‖cross nn N‖ ≤ D := by
    have e1 : cross nn N = cross nn (N - N₀) := by
      rw [cross_sub_right, hN₀, cross_smul_right]
      have : cross nn nn = 0 := by ext k; fin_cases k <;> simp [cross] <;> ring
      rw [this, smul_zero, sub_zero]
    rw [e1]
    have := norm_cross_le nn (N - N₀)
    rw [norm_nn, one_mul] at this
    exact this.trans hN
  obtain ⟨R, hR, h1, h2⟩ := exists_align norm_nn hpos
  have hK6 : K 6 1 = K 6 2 := by rw [hK, SolidFamily.solid_eq]; simp [fam]
  have flat : ∀ v, ⟪N, v⟫ = 0 → (R.toEuclideanLin v + K 6) 1 = (R.toEuclideanLin v + K 6) 2 := fun v hv => by
    have h3 := h1 v hv
    rw [inner_nn] at h3
    have h4 := (mul_eq_zero.mp h3).resolve_left r2.ne'
    rw [PiLp.add_apply, PiLp.add_apply, hK6]; linarith only [h4]
  refine ⟨R, hR, fun i hi => ?_, fun i => ?_⟩
  · rcases hi with rfl | rfl | rfl <;> refine flat _ ?_ <;>
      simp [N, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  · have h3 := (hc i (List.mem_finRange _)).2
    have h4 : (((edge M 6 i).lenBound + 2 * ε : ℕ) : ℝ) * (1000 * D) ≤ (e - 2 * ε) * (1414 * ((spreadQ M).lowerBound : ℝ) - 1000 * D) := by
      exact_mod_cast h3
    have nX : ‖K i - K 6‖ ≤ (edge M 6 i).lenBound := by rw [hK, ← eval_edge]; exact AffineVec.norm_eval_le _ ht
    have nP : ‖P i - P 6‖ ≤ (edge M 6 i).lenBound + 2 * ε := by
      have := norm_add_le ((P i - P 6) - (K i - K 6)) (K i - K 6)
      rw [sub_add_cancel] at this
      linarith only [nX, this, hd i]
    have h5 : ‖cross nn N‖ / ⟪nn, N⟫ * ‖P i - P 6‖ ≤ e - 2 * ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have h6 := mul_le_mul hcr nP (norm_nonneg _) (by positivity)
      have h7 : (0 : ℝ) ≤ e - 2 * ε := by
        have : ((2 * ε : ℕ) : ℝ) ≤ e := by exact_mod_cast he
        push_cast at this; linarith only [this]
      have h8 := mul_le_mul_of_nonneg_left hin h7
      push_cast at h4
      linarith only [h6, h8, h4]
    have e1 : R.toEuclideanLin (P i - P 6) + K 6 - K i =
        (R.toEuclideanLin (P i - P 6) - (P i - P 6)) + ((P i - P 6) - (K i - K 6)) := by abel
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith only [(h2 (P i - P 6)).trans h5, hd i])

/-! ## One mirror -/

/-- Two solids that differ by an isometry and by the names of the vertices. -/
theorem isRupert_back {P Q : Fin 7 → ℝ³} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : ℝ³)
    (π : Equiv.Perm (Fin 7)) (hQ : ∀ i, Q i = L.toEuclideanLin (P (π i)) + v) (h : IsRupert (univ.image Q)) : IsRupert (univ.image P) := by
  have hLL : L.transpose * L = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hL
  have hLt : L.transpose ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simpa using hLL
  have := Noperts.isRupert_image_similarity (-L.transpose.toEuclideanLin v) 1 one_pos L.transpose hLt _ h
  rw [image_image] at this
  rw [← Minimality.CaseC18.isRupert_image_comp_perm P π]
  convert this using 2
  funext i
  simp only [Function.comp_apply, hQ, map_add, ← MinimalityExtra.tel_mul, hLL, one_smul]
  simp

/-- The mirror. -/
noncomputable abbrev Sm : Matrix (Fin 3) (Fin 3) ℝ := permMat ps12

theorem Sm_orth : Sm ∈ Matrix.orthogonalGroup (Fin 3) ℝ := permMat_orth (by decide)

theorem Sm_Sm (v : ℝ³) : Sm.toEuclideanLin (Sm.toEuclideanLin v) = v := by
  ext k; simp only [permMat_apply]; fin_cases k <;> rfl

theorem inner_Sm (u v : ℝ³) : ⟪Sm.toEuclideanLin u, Sm.toEuclideanLin v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, permMat_apply]; simp [ps12]; ring

theorem norm_Sm (v : ℝ³) : ‖Sm.toEuclideanLin v‖ = ‖v‖ := by
  rw [@norm_eq_sqrt_real_inner, inner_Sm, ← @norm_eq_sqrt_real_inner]

theorem ss_ss (i : Fin 7) : ss12 (ss12 i) = i := by revert i; decide

theorem oddD_neg (x : Fin 6 → ℝ) (i : Fin 7) : oddD (displacement1 (-x)) (displacement4 (-x)) i = -oddD (displacement1 x) (displacement4 x) i := by
  ext k; fin_cases i <;> fin_cases k <;> simp [oddD, displacement1, displacement4]

theorem rupert_or_mirror {c : Cube.Int3} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) {ε e : ℕ} (he : e ≤ 1000)
    (hA : alignOK ε e (familyCube c) = true) (hS : HalfOpensWithin e ((familyCube c).solid t)) {P : Fin 7 → ℝ³}
    (hP : ∀ i, ‖P i - (familyCube c).solid t i‖ ≤ ε) : IsRupert (univ.image P) ∨
      ∀ i j, ⟪P (ss12 i) - P 6, P (ss12 j) - P 6⟫ = ⟪P i - P 6, P j - P 6⟫ := by
  obtain ⟨R, hR⟩ := exists_aligned_of hA ht hP
  have hbig : ∀ i, ‖(familyCube c).solid t i‖ ≤ 140000000 := fun i => by
    simp only [alignOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hA
    exact (AffineVec.norm_eval_le _ ht).trans (by exact_mod_cast (hA.1.1.2 i (List.mem_finRange _)).1)
  set K := (familyCube c).solid t with hK
  have hSK : ∀ i, Sm.toEuclideanLin (K i) = K (ss12 i) := fun i => by rw [hK, SolidFamily.solid_eq]; exact fam_sym12 _ _ _ _ _ i
  set Q : Fin 7 → ℝ³ := fun i => R.toEuclideanLin (P i - P 6) + K 6 with hQ
  let E : Fin 7 → ℝ³ := fun i => (1 / 2 : ℝ) • (Q i + Sm.toEuclideanLin (Q (ss12 i)))
  let O : Fin 7 → ℝ³ := fun i => (1 / 2 : ℝ) • (Q i - Sm.toEuclideanLin (Q (ss12 i)))
  have hEO : ∀ i, E i + O i = Q i := fun i => by simp only [E, O]; module
  have hEO' : ∀ i, E i - O i = Sm.toEuclideanLin (Q (ss12 i)) := fun i => by simp only [E, O]; module
  have near : ∀ i, ‖Q i - K i‖ ≤ e := hR.near
  have near' : ∀ i, ‖Sm.toEuclideanLin (Q (ss12 i)) - K i‖ ≤ e := fun i => by
    have h1 : K i = Sm.toEuclideanLin (K (ss12 i)) := by rw [hSK, ss_ss]
    rw [h1, ← map_sub, norm_Sm]; exact near _
  have half : ∀ v : ℝ³, ‖(1 / 2 : ℝ) • v‖ = 1 / 2 * ‖v‖ := fun v => by rw [norm_smul]; norm_num
  have hE : ∀ i, ‖E i - K i‖ ≤ e := fun i => by
    have e1 : E i - K i = (1 / 2 : ℝ) • ((Q i - K i) + (Sm.toEuclideanLin (Q (ss12 i)) - K i)) := by simp only [E]; module
    rw [e1, half]
    linarith [norm_add_le (Q i - K i) (Sm.toEuclideanLin (Q (ss12 i)) - K i), near i, near' i]
  have hO : ∀ i, ‖O i‖ ≤ e := fun i => by
    have e1 : O i = (1 / 2 : ℝ) • ((Q i - K i) - (Sm.toEuclideanLin (Q (ss12 i)) - K i)) := by simp only [O]; module
    rw [e1, half]
    linarith [norm_sub_le (Q i - K i) (Sm.toEuclideanLin (Q (ss12 i)) - K i), near i, near' i]
  let x : Fin 6 → ℝ := ![-2 * O 1 0, -2 * O 1 1, -2 * O 1 2, -2 * O 4 0, -2 * O 4 1, -2 * O 4 2]
  have hx : ∀ i, oddD (displacement1 x) (displacement4 x) i = -((2 : ℝ) • O i) := by
    have fix : ∀ i, i = 0 ∨ i = 3 ∨ i = 6 → O i = 0 := fun i hi => by
      have h1 := hR.plane i hi
      have h2 : ss12 i = i := by rcases hi with rfl | rfl | rfl <;> rfl
      have h3 : Sm.toEuclideanLin (Q i) = Q i := by
        ext k; rw [permMat_apply]; fin_cases k
        · rfl
        · exact h1.symm
        · exact h1
      simp only [O, h2, h3, sub_self, smul_zero]
    have flip : ∀ i, O (ss12 i) = -Sm.toEuclideanLin (O i) := fun i => by
      simp only [O, ss_ss, map_smul, map_sub, Sm_Sm]; module
    have f2 : O 2 = -Sm.toEuclideanLin (O 1) := flip 1
    have f5 : O 5 = -Sm.toEuclideanLin (O 4) := flip 4
    intro i
    fin_cases i
    · simp [oddD, fix 0 (by simp)]
    · ext k; fin_cases k <;> simp [oddD, displacement1, x]
    · ext k; fin_cases k <;> simp only [Fin.reduceFinMk, f2] <;> simp [oddD, displacement1, x, permMat_apply, ps12]
    · simp [oddD, fix 3 (by simp)]
    · ext k; fin_cases k <;> simp [oddD, displacement4, x]
    · ext k; fin_cases k <;> simp only [Fin.reduceFinMk, f5] <;> simp [oddD, displacement4, x, permMat_apply, ps12]
    · simp [oddD, fix 6 (by simp)]
  have hxn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≤ (3 * e : ℝ) ^ 2 := by
    have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 = 4 * nq (O 1) + 4 * nq (O 4) := by
      simp [x, nq]; ring
    rw [h1, nq_eq, nq_eq]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hO 1) 2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hO 4) 2
    linarith only [h2, h3, sq_nonneg (e : ℝ)]
  have back : IsRupert (univ.image Q) → IsRupert (univ.image P) := fun h =>
    isRupert_back hR.rot.1 (K 6 - R.toEuclideanLin (P 6)) (Equiv.refl _) (fun i => by
      simp only [hQ, map_sub, Equiv.refl_apply]; abel) h
  have he' : (e : ℝ) ≤ 1000 := by exact_mod_cast he
  by_cases h0 : x = 0
  · right
    have h1 : ∀ i, O i = 0 := fun i => by
      have h2 := hx i
      have h3 : oddD (displacement1 x) (displacement4 x) i = 0 := by
        rw [h0]; ext k; fin_cases i <;> fin_cases k <;> simp [oddD, displacement1, displacement4]
      rw [h3] at h2
      exact (smul_eq_zero.mp (neg_eq_zero.mp h2.symm)).resolve_left (by norm_num)
    have h2 : ∀ i, Q (ss12 i) = Sm.toEuclideanLin (Q i) := fun i => by
      have h3 := h1 (ss12 i)
      simp only [O, ss_ss] at h3
      exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num))
    have h3 : ∀ i j, ⟪P i - P 6, P j - P 6⟫ = ⟪Q i - K 6, Q j - K 6⟫ := fun i j => by
      simp only [hQ, add_sub_cancel_right, inner_toEuclideanLin_SO3 hR.rot]
    have h4 : Sm.toEuclideanLin (K 6) = K 6 := hSK 6
    intro i j
    have h5 : ∀ i, Sm.toEuclideanLin (Q i) - K 6 = Sm.toEuclideanLin (Q i - K 6) := fun i => by rw [map_sub, h4]
    rw [h3, h3, h2, h2, h5, h5, inner_Sm]
  left
  obtain ⟨u, hS⟩ := hS
  rcases le_total 0 (u.form x) with hu | hu
  · obtain ⟨w, W, T', C, s, hw, hW, hV, hC, hG⟩ := hS x h0 hu hxn
    have ev : ∀ i, velo K O W T' i = velocity K x W T' i := fun i => by simp only [velo, velocity, hx]; abel
    refine back ?_
    have := isRupert_of_bounds (K := K) (E := E) (O := O) (S := Sm) Sm_orth (σ := ss12) (fun i => by
      rw [hEO, hEO', ss_ss]) he' rfl hbig hE hO hw hW (fun i => by rw [ev]; exact hV i) hC (fun i => by rw [ev]; exact hG i)
    simpa only [hEO] using this
  · obtain ⟨w, W, T', C, s, hw, hW, hV, hC, hG⟩ := hS (-x) (neg_ne_zero.mpr h0)
      (by rw [map_neg]; linarith) (by simpa using hxn)
    have ev : ∀ i, velo K (fun i => -O i) W T' i = velocity K (-x) W T' i := fun i => by
      simp only [velo, velocity, oddD_neg, hx, smul_neg]; abel
    have := isRupert_of_bounds (K := K) (E := E) (O := fun i => -O i) (S := Sm) Sm_orth (σ := ss12) (fun i => by
      rw [← sub_eq_add_neg, sub_neg_eq_add, hEO, hEO', Sm_Sm]) he' rfl hbig hE (fun i => by rw [norm_neg]; exact hO i) hw hW
      (fun i => by rw [ev]; exact hV i) hC (fun i => by rw [ev]; exact hG i)
    refine back (isRupert_back Sm_orth 0 ⟨ss12, ss12, ss_ss, ss_ss⟩ (fun i => ?_) this)
    rw [← sub_eq_add_neg, hEO', add_zero]; rfl

/-! ## Two mirrors -/

/-- A permutation of the coordinates as a permutation of the vertices. -/
def act (π : Equiv.Perm (Fin 3)) : Fin 7 → Fin 7 := ![![0, 1, 2] (π 0), ![0, 1, 2] (π 1), ![0, 1, 2] (π 2),
  ![3, 4, 5] (π 0), ![3, 4, 5] (π 1), ![3, 4, 5] (π 2), 6]

/-- The other mirror. -/
def ss01 : Fin 7 → Fin 7 := fun i => sr2 (ss12 (sr i))

theorem act_cases : ∀ π : Equiv.Perm (Fin 3), (∀ i, act π i = i) ∨ (∀ i, act π i = ss12 i) ∨ (∀ i, act π i = ss01 i) ∨
    (∀ i, act π i = ss12 (ss01 i)) ∨ (∀ i, act π i = ss01 (ss12 i)) ∨ (∀ i, act π i = ss12 (ss01 (ss12 i))) := by decide

theorem act_inv : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), act π (act π⁻¹ i) = i := by decide

theorem act_low : ∀ (π : Equiv.Perm (Fin 3)) (k : Fin 3), act π (![0, 1, 2] k) = ![0, 1, 2] (π k) := by decide

/-- Three vectors with equal lengths and equal angles give an orthonormal frame with the same symmetry. -/
theorem exists_frame {v : Fin 3 → ℝ³} {α β : ℝ} (hv : ∀ j k, ⟪v j, v k⟫ = if j = k then α else β) (hab : 0 < α - β)
    (hgam : 0 < α + 2 * β) : ∃ p q : ℝ, ∀ j k, ⟪p • v j + q • (v 0 + v 1 + v 2), p • v k + q • (v 0 + v 1 + v 2)⟫ =
      if j = k then 1 else 0 := by
  set γ := α + 2 * β with hγ
  set p := (√(α - β))⁻¹ with hp
  have hp2 : p ^ 2 * (α - β) = 1 := by rw [hp, inv_pow, Real.sq_sqrt hab.le, inv_mul_cancel₀ hab.ne']
  set q := (√γ - p * γ) / (3 * γ) with hq
  have hq2 : p ^ 2 * β + 2 * p * q * γ + 3 * q ^ 2 * γ = 0 := by
    have h3 : 3 * γ * q = √γ - p * γ := by rw [hq]; field_simp
    have h4 : √γ ^ 2 = γ := Real.sq_sqrt hgam.le
    have h5 : 3 * γ * (p ^ 2 * β + 2 * p * q * γ + 3 * q ^ 2 * γ) = 0 := by
      have : 3 * γ * (p ^ 2 * β + 2 * p * q * γ + 3 * q ^ 2 * γ) = (3 * γ * q + p * γ) ^ 2 - p ^ 2 * γ ^ 2 + 3 * γ * p ^ 2 * β := by ring
      rw [this, h3]
      have h6 : γ - 3 * β = α - β := by rw [hγ]; ring
      linear_combination h4 - γ * hp2 + p ^ 2 * γ * (-1) * h6
    exact (mul_eq_zero.mp h5).resolve_left (by positivity)
  have s1 : ∀ j, ⟪v j, v 0 + v 1 + v 2⟫ = γ := fun j => by
    rw [inner_add_right, inner_add_right, hv, hv, hv, hγ]; fin_cases j <;> simp <;> ring
  have s2 : ∀ j, ⟪v 0 + v 1 + v 2, v j⟫ = γ := fun j => (real_inner_comm _ _).trans (s1 j)
  have s3 : ⟪v 0 + v 1 + v 2, v 0 + v 1 + v 2⟫ = 3 * γ := by
    rw [inner_add_left, inner_add_left, s1, s1, s1]; ring
  refine ⟨p, q, fun j k => ?_⟩
  have h3 : ⟪p • v j + q • (v 0 + v 1 + v 2), p • v k + q • (v 0 + v 1 + v 2)⟫ = p ^ 2 * ⟪v j, v k⟫ + 2 * p * q * γ + 3 * q ^ 2 * γ := by
    rw [inner_add_left (p • v j), inner_add_right (p • v j), inner_add_right (q • (v 0 + v 1 + v 2))]
    simp only [real_inner_smul_left, real_inner_smul_right, s1, s2, s3]
    ring
  rw [h3, hv]
  split
  · linear_combination hp2 + hq2
  · exact hq2

theorem exists_symmetry {P : Fin 7 → ℝ³} (h1 : ∀ i j, ⟪P (ss12 i) - P 6, P (ss12 j) - P 6⟫ = ⟪P i - P 6, P j - P 6⟫)
    (h2 : ∀ i j, ⟪P (ss01 i) - P 6, P (ss01 j) - P 6⟫ = ⟪P i - P 6, P j - P 6⟫) (hd : P 0 ≠ P 1)
    (hs : (P 0 - P 6) + (P 1 - P 6) + (P 2 - P 6) ≠ 0) :
    ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (P i) (π k) = g (P j) k := by
  have hG : ∀ π i j, ⟪P (act π i) - P 6, P (act π j) - P 6⟫ = ⟪P i - P 6, P j - P 6⟫ := fun π i j => by
    rcases act_cases π with h | h | h | h | h | h <;> simp only [h, h1, h2]
  let v : Fin 3 → ℝ³ := fun k => P (![0, 1, 2] k) - P 6
  have hGv : ∀ (π : Equiv.Perm (Fin 3)) j k, ⟪v (π j), v (π k)⟫ = ⟪v j, v k⟫ := fun π j k => by
    have := hG π (![0, 1, 2] j) (![0, 1, 2] k)
    rwa [act_low, act_low] at this
  set α := ⟪v 0, v 0⟫ with hα
  set β := ⟪v 0, v 1⟫ with hβ
  have hv : ∀ j k, ⟪v j, v k⟫ = if j = k then α else β := by
    have a1 := hGv (Equiv.swap 0 1) 0 0
    have a2 := hGv (Equiv.swap 0 2) 0 0
    have b1 := hGv (Equiv.swap 1 2) 0 1
    have b2 := hGv (Equiv.swap 0 2) 0 1
    simp [Equiv.swap_apply_def] at a1 a2 b1 b2
    have c1 : ⟪v 1, v 0⟫ = β := real_inner_comm _ _
    have c2 : ⟪v 2, v 0⟫ = β := (real_inner_comm _ _).trans b1
    have c3 : ⟪v 1, v 2⟫ = β := (real_inner_comm _ _).trans b2
    intro j k
    fin_cases j <;> fin_cases k <;> simp [c1, c2, c3, b1, b2, hα, hβ] <;> simp [a1, a2]
  have hab : 0 < α - β := by
    have h3 : ⟪v 0 - v 1, v 0 - v 1⟫ = 2 * (α - β) := by
      simp only [inner_sub_left, inner_sub_right, hv]; simp; ring
    have h4 : 0 < ⟪v 0 - v 1, v 0 - v 1⟫ := real_inner_self_pos.mpr (by
      simp only [v]; intro h; apply hd; simpa [sub_eq_zero] using h)
    linarith
  have hgam : 0 < α + 2 * β := by
    have h3 : ⟪v 0 + v 1 + v 2, v 0 + v 1 + v 2⟫ = 3 * (α + 2 * β) := by
      simp only [inner_add_left, inner_add_right, hv]; simp; ring
    have h4 : 0 < ⟪v 0 + v 1 + v 2, v 0 + v 1 + v 2⟫ := real_inner_self_pos.mpr hs
    linarith
  obtain ⟨p, q, he⟩ := exists_frame hv hab hgam
  let e : Fin 3 → ℝ³ := fun k => p • v k + q • (v 0 + v 1 + v 2)
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k => e j k
  have hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext j k
    have := he j k
    rw [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    exact sum_congr rfl fun m _ => mul_comm (e j m) (e k m)
  have hLv : ∀ y k, L.toEuclideanLin y k = ⟪e k, y⟫ := fun y k => by
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hLt : L.transpose * L = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hL
  have hLn : ∀ y, ‖L.toEuclideanLin y‖ = ‖y‖ := fun y => by
    have h3 : ⟪L.toEuclideanLin y, L.toEuclideanLin y⟫ = ⟪y, y⟫ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← MinimalityExtra.tel_mul, hLt]
      simp
    rw [@norm_eq_sqrt_real_inner, h3, ← @norm_eq_sqrt_real_inner]
  let l : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := LinearIsometry.toLinearIsometryEquiv ⟨L.toEuclideanLin, hLn⟩ rfl
  have hl : ∀ y, l y = L.toEuclideanLin y := fun y => rfl
  refine ⟨l.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (-l (P 6))), fun π i => ⟨act π⁻¹ i, fun k => ?_⟩⟩
  have hg : ∀ y k, (l.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (-l (P 6)))) y k = ⟪e k, y - P 6⟫ := fun y k => by
    have : (l.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (-l (P 6)))) y = L.toEuclideanLin (y - P 6) := by
      rw [map_sub, ← hl, ← hl, sub_eq_neg_add]; rfl
    rw [this, hLv]
  rw [hg, hg]
  set j := act π⁻¹ i with hj
  have hi : i = act π j := (act_inv π i).symm
  have h3 : ∀ m, ⟪v (π m), P (act π j) - P 6⟫ = ⟪v m, P j - P 6⟫ := fun m => by
    have := hG π (![0, 1, 2] m) j
    rwa [act_low] at this
  have h4 : ∀ y, ⟪v 0 + v 1 + v 2, y⟫ = ∑ m, ⟪v m, y⟫ := fun y => by
    simp only [inner_add_left, Fin.sum_univ_three]
  rw [hi]
  simp only [e, inner_add_left _ (q • _), inner_smul_left, h4, h3]
  rw [← Equiv.sum_comp π fun m => ⟪v m, P (act π j) - P 6⟫]
  simp only [h3]

/-! ## The results -/

/-- Near a solid of the family that has all bounds, only solids with the symmetry can be Noperts. -/
theorem near_of_halfOpensWithin {ε e : ℕ} (he : e ≤ 1000) (hA : ∀ c ∈ cubeCenters, alignOK ε e (familyCube c) = true)
    {c : Cube.Int3} (hc : c ∈ cubeCenters) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (hS : HalfOpensWithin e ((familyCube c).solid t)) {P : Fin 7 → ℝ³}
    (hP : ∀ i, ‖P i - (familyCube c).solid t i‖ ≤ ε) : IsRupert (univ.image P) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (P i) (π k) = g (P j) k := by
  have hA := hA c hc
  -- the solid turned by a third of a turn
  let P' : Fin 7 → ℝ³ := fun j => (permMat pr).toEuclideanLin (P (sr2 j))
  have hpr : permMat pr ∈ Matrix.orthogonalGroup (Fin 3) ℝ := permMat_orth (by decide)
  have npr : ∀ v, ‖(permMat pr).toEuclideanLin v‖ = ‖v‖ := fun v => by
    rw [@norm_eq_sqrt_real_inner, inner_pr, ← @norm_eq_sqrt_real_inner]
  have hP' : ∀ i, ‖P' i - (familyCube c).solid t i‖ ≤ ε := fun i => by
    have h1 : (familyCube c).solid t i = (permMat pr).toEuclideanLin ((familyCube c).solid t (sr2 i)) := by
      rw [SolidFamily.solid_eq, ← fam_sr]; congr 1; revert i; decide
    rw [h1, ← map_sub, npr]; exact hP _
  rcases rupert_or_mirror ht he hA hS hP with h | h1
  · exact .inl h
  rcases rupert_or_mirror ht he hA hS hP' with h | h2
  · exact .inl (isRupert_back hpr 0 ⟨sr2, sr, by decide, by decide⟩ (fun i => by rw [add_zero]; rfl) h)
  right
  have h2' : ∀ i j, ⟪P (ss01 i) - P 6, P (ss01 j) - P 6⟫ = ⟪P i - P 6, P j - P 6⟫ := fun i j => by
    have h3 := h2 (sr i) (sr j)
    have e6 : sr2 6 = 6 := rfl
    have es : ∀ i, sr2 (sr i) = i := by decide
    simp only [P', ← map_sub, inner_pr, e6, es] at h3
    exact h3
  simp only [alignOK, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨-, hF⟩, hU⟩ := hA
  have co : ∀ i k, |P i k - (familyCube c).solid t i k| ≤ ε := fun i k => by
    have := (PiLp.norm_apply_le (P i - (familyCube c).solid t i) k).trans (hP i)
    simpa using this
  have a0 := abs_le.mp (co 0 0); have a1 := abs_le.mp (co 1 0); have a2 := abs_le.mp (co 2 0); have a6 := abs_le.mp (co 6 0)
  rw [SolidFamily.solid_eq] at a0 a1 a2 a6
  simp [fam] at a0 a1 a2 a6
  refine exists_symmetry h1 h2' (fun h => ?_) (fun h => ?_)
  · have h3 := AffineFn.lowerBound_le (edge (familyCube c) 0 1).x ht
    have h4 : ((2 * ε : ℤ) : ℝ) < _ := (Int.cast_lt (R := ℝ).mpr hF).trans_le h3
    have h5 : (edge (familyCube c) 0 1).x.eval t = (familyCube c).b.eval t - (familyCube c).a.eval t := by
      simp only [edge, SolidFamily.vertex, AffineFn.sub, AffineFn.eval]; push_cast; ring
    rw [h5] at h4
    push_cast at h4
    have h6 : P 0 0 = P 1 0 := by rw [h]
    linarith
  · let U : AffineFn := ⟨(edge (familyCube c) 6 0).x.p + 2 * (edge (familyCube c) 6 0).y.p, (edge (familyCube c) 6 0).x.q + 2 * (edge (familyCube c) 6 0).y.q,
      (edge (familyCube c) 6 0).x.r + 2 * (edge (familyCube c) 6 0).y.r, (edge (familyCube c) 6 0).x.s + 2 * (edge (familyCube c) 6 0).y.s⟩
    have h3 := AffineFn.lowerBound_le U ht
    have h4 : ((6 * ε : ℤ) : ℝ) < _ := (Int.cast_lt (R := ℝ).mpr hU).trans_le h3
    have h5 : U.eval t = (familyCube c).a.eval t + 2 * (familyCube c).b.eval t - 3 * (familyCube c).h.eval t := by
      simp only [U, edge, SolidFamily.vertex, AffineFn.sub, AffineFn.eval]; push_cast; ring
    rw [h5] at h4
    push_cast at h4
    have h6 : (P 0 - P 6 + (P 1 - P 6) + (P 2 - P 6)) 0 = 0 := by rw [h]; rfl
    simp only [PiLp.add_apply, PiLp.sub_apply] at h6
    linarith

theorem mem_cubeCenters : ∀ c ∈ MinimalityExtra.septopertFamilyCubes, (⟨c.1, c.2.1, c.2.2⟩ : Int3) ∈ cubeCenters := by decide +kernel

/-- A solid of the family, as a solid of a cube. -/
theorem familyMember_eq (c : ℤ × ℤ × ℤ) (p : Fin 3 → ℝ) : MinimalityExtra.septopertFamilyMember p =
    (familyCube ⟨c.1, c.2.1, c.2.2⟩).solid ![(p 0 - c.1) / 16, (p 1 - c.2.1) / 16, (p 2 - c.2.2) / 16] := by
  rw [solid_familyCube]
  congr 1; funext i; fin_cases i <;> simp [Int3.coord] <;> ring

/-- `SeptopertFamilyIsUniqueWithin120` follows from `HalfOpensWithin 800` for all solids of the 49 cubes. -/
theorem _root_.MinimalityExtra.septopertFamilyIsUniqueWithin120_of_halfOpensWithin
    (hS : ∀ c ∈ cubeCenters, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → HalfOpensWithin 800 ((familyCube c).solid t)) :
    MinimalityExtra.SeptopertFamilyIsUniqueWithin120 := by
  intro c hc p hp w hw
  have ht : ∀ i, |(![(p 0 - c.1) / 16, (p 1 - c.2.1) / 16, (p 2 - c.2.2) / 16] : Fin 3 → ℝ) i| ≤ 1 := by
    have h0 := abs_le.mp hp.1; have h1 := abs_le.mp hp.2.1; have h2 := abs_le.mp hp.2.2
    intro i
    rw [abs_le]
    fin_cases i <;> simp <;> constructor <;> linarith
  rw [familyMember_eq c p] at hw
  exact near_of_halfOpensWithin (ε := 120) (e := 800) (by norm_num) alignOK_cubeCenters (mem_cubeCenters c hc) ht
    (by exact_mod_cast hS _ (mem_cubeCenters c hc) _ ht) (by exact_mod_cast hw)

/-- The bound without a size follows. -/
theorem _root_.MinimalityExtra.septopertFamilyIsLocallyUnique_of_within (h : MinimalityExtra.SeptopertFamilyIsUniqueWithin120) :
    MinimalityExtra.SeptopertFamilyIsLocallyUnique :=
  ⟨120, by norm_num, fun c hc p hp w hw => h c hc p hp w fun i => (hw i).le⟩

theorem abs_center_le : ∀ c ∈ MinimalityExtra.septopertFamilyCubes, |c.1| ≤ 80 ∧ |c.2.1| ≤ 80 := by decide +kernel

theorem dist_member_le {c : ℤ × ℤ × ℤ} (hc : c ∈ MinimalityExtra.septopertFamilyCubes) {t : Fin 3 → ℝ} (h0 : |t 0 - c.1| ≤ 16)
    (h1 : |t 1 - c.2.1| ≤ 16) :
    dist (MinimalityExtra.septopertFamilyMember t 0) (MinimalityExtra.septopertFamilyMember t 1) ≤ 240000000 := by
  obtain ⟨b0, b1⟩ := abs_center_le c hc
  have b0 : |(c.1 : ℝ)| ≤ 80 := by exact_mod_cast b0
  have b1 : |(c.2.1 : ℝ)| ≤ 80 := by exact_mod_cast b1
  rw [abs_le] at *
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  simp [MinimalityExtra.septopertFamilyMember]
  have k : ∀ y : ℝ, -130000000 ≤ y → y ≤ 130000000 → y ^ 2 ≤ 130000000 ^ 2 := fun y h h' => sq_le_sq' h h'
  have k1 := k (-94063800 + 17512 * t 0 - (32765100 + 1029 * t 0 + 15463 * t 1)) (by linarith) (by linarith)
  have k2 := k (32765100 + 1029 * t 0 + 15463 * t 1 - (-94063800 + 17512 * t 0)) (by linarith) (by linarith)
  linarith

theorem _root_.MinimalityExtra.symmetricNopertsAreUniqueWithin_of_family (H : MinimalityExtra.SeptopertFamilyIsUniqueWithin120) :
    MinimalityExtra.SymmetricNopertsAreUniqueWithin := by
  intro a p q hS hL w hw
  obtain ⟨c, hc, t, ht, s, g, hs, hv⟩ := MinimalityExtra.symmetricNopertsLieInCubes a p q hS hL
  have hd : dist (p 0) (p 1) ≤ s * 240000000 := by
    have e0 : p 0 = g (s • MinimalityExtra.septopertFamilyMember t 0) := hv 0
    have e1 : p 1 = g (s • MinimalityExtra.septopertFamilyMember t 1) := hv 1
    rw [e0, e1, g.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (dist_member_le hc ht.1 ht.2.1) hs.le
  let w' : Fin 7 → ℝ³ := fun i => s⁻¹ • g.symm (w i)
  have ew : ∀ i, w i = g (s • w' i) := fun i => by
    simp only [w', smul_inv_smul₀ hs.ne', AffineIsometryEquiv.apply_symm_apply]
  have h1 : ∀ i, ‖w' i - MinimalityExtra.septopertFamilyMember t i‖ ≤ 120 := fun i => by
    have h2 := hw i
    rw [hv, ew, ← dist_eq_norm, g.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs] at h2
    rw [← dist_eq_norm]
    exact le_of_mul_le_mul_left (h2.trans (by linarith)) hs
  rcases H c hc t ht w' h1 with h2 | ⟨f, hf⟩
  · left
    have h3 := Domain.image_affine g (w := fun i => s • w' i) (by
      have := Noperts.isRupert_image_smul s hs.ne' _ h2
      rwa [Finset.image_image] at this)
    simpa only [← ew] using h3
  · right
    let F := g.symm.trans (f.linearIsometryEquiv.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (s • f 0)))
    have key : ∀ i, F (w i) = s • f (w' i) := fun i => by
      have h3 := f.map_vadd 0 (w' i)
      simp only [vadd_eq_add, add_zero] at h3
      rw [ew i, h3]
      simp only [F, AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, map_smul, smul_add]
      rw [add_comm]
    refine ⟨F, fun π i => ?_⟩
    obtain ⟨j, hj⟩ := hf π i
    refine ⟨j, fun k => ?_⟩
    rw [key, key]
    simp only [PiLp.smul_apply, hj k]

/-- The bound without a size follows. -/
theorem _root_.MinimalityExtra.symmetricNopertsAreLocallyUnique_of_within (h : MinimalityExtra.SymmetricNopertsAreUniqueWithin) :
    MinimalityExtra.SymmetricNopertsAreLocallyUnique :=
  ⟨1 / 2000000, by norm_num, fun a p q hS hL w hw => h a p q hS hL w fun i => (hw i).le⟩

end NearSept.Near
