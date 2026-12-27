module

public import MinimalityExtra.TriakisTetrahedron
public import MinimalityExtra.ThreefoldNear
public import Nopert
public import Mathlib.Topology.MetricSpace.Similarity
import MinimalityExtra.PassageSymmetry

/-!
# Triakis tetrahedra near a rigid one

`solid a` is a regular tetrahedron `p` with the tops `-a p` of pyramids on its faces (`TriakisTetrahedron.lean`).

`isNopert_near`: Let `1/3 < a₀` and `3 a₀² < 1`. Suppose that `solid a₀` fits into itself, contact allowed, only by the 24 symmetries of the tetrahedron
(`FitsOnlyTrivially`), and that all views are rigid to first order, except the normals of the mirrors. Then all `solid a` with `a` close to `a₀` are
Noperts. The proof takes a limit of passages. The limit is a fit of `solid a₀`, so it is a symmetry; this symmetry is one of all the solids, and
after the inner poses are corrected by it both poses have the same limit. Then `RigidAt.no_limit` and `MirrorView.no_limit` give a contradiction.

`eq_of_similar`: For `0 < a ≤ 3/5` no two of the solids are similar: the longest edges have the length `√8` and the shortest distance is `√8 a`.
-/

@[expose] public section

open Finset Filter Topology
open scoped RealInnerProductSpace Matrix Similar

namespace TriakisTetrahedron

open MinimalityExtra Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### The symmetries -/

/-- The corners of the tetrahedron, with integer coordinates. -/
def cornerZ : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The corners of the tetrahedron. -/
def corner (i : Fin 4) : ℝ³ := !₂[(cornerZ i 0 : ℝ), (cornerZ i 1 : ℝ), (cornerZ i 2 : ℝ)]

/-- The index of the corner `i`, and of the top opposite to it. -/
def tip (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
/-- The index of the top `-a p` for the corner `p` with the index `i`. -/
def top (i : Fin 4) : Fin 8 := Fin.natAdd 4 i

theorem cases8 (i : Fin 8) : (∃ k, i = tip k) ∨ ∃ k, i = top k := by
  revert i; decide

theorem solid_tip (a : ℝ) (i : Fin 4) : solid a (tip i) = corner i := by
  ext k; fin_cases i <;> fin_cases k <;> simp [solid, tip, corner, cornerZ]

theorem solid_top (a : ℝ) (i : Fin 4) : solid a (top i) = -a • corner i := by
  ext k; fin_cases i <;> fin_cases k <;> simp [solid, top, corner, cornerZ]

/-- Four times the matrix of the symmetry that permutes the corners by `π`. -/
def symZ (π : Equiv.Perm (Fin 4)) (r c : Fin 3) : ℤ := ∑ i, cornerZ (π i) r * cornerZ i c

theorem symZ_orth : ∀ (π : Equiv.Perm (Fin 4)) (r s : Fin 3), symZ π r 0 * symZ π s 0 + symZ π r 1 * symZ π s 1 + symZ π r 2 * symZ π s 2 =
    if r = s then 16 else 0 := by decide +kernel

theorem symZ_map : ∀ (π : Equiv.Perm (Fin 4)) (j : Fin 4) (r : Fin 3),
    symZ π r 0 * cornerZ j 0 + symZ π r 1 * cornerZ j 1 + symZ π r 2 * cornerZ j 2 = 4 * cornerZ (π j) r := by decide +kernel

/-- The symmetry that permutes the corners by `π`. -/
noncomputable def symm (π : Equiv.Perm (Fin 4)) : M₃ := Matrix.of fun r c => (symZ π r c : ℝ) / 4

theorem symm_orth (π : Equiv.Perm (Fin 4)) : symm π * (symm π)ᵀ = 1 := by
  ext r s
  have h : ((symZ π r 0 * symZ π s 0 + symZ π r 1 * symZ π s 1 + symZ π r 2 * symZ π s 2 : ℤ) : ℝ) = ((if r = s then 16 else 0 : ℤ) : ℝ) :=
    congrArg _ (symZ_orth π r s)
  push_cast at h
  simp only [symm, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs at h ⊢ <;> linarith

theorem symm_corner (π : Equiv.Perm (Fin 4)) (j : Fin 4) : (symm π).toEuclideanLin (corner j) = corner (π j) := by
  ext r
  have h : ((symZ π r 0 * cornerZ j 0 + symZ π r 1 * cornerZ j 1 + symZ π r 2 * cornerZ j 2 : ℤ) : ℝ) = ((4 * cornerZ (π j) r : ℤ) : ℝ) :=
    congrArg _ (symZ_map π j r)
  push_cast at h
  rw [tel_apply]
  simp only [symm, Matrix.of_apply]
  have e : ∀ i, corner i r = (cornerZ i r : ℝ) := fun i => by fin_cases r <;> rfl
  rw [e]
  simp only [corner, Matrix.cons_val]
  linarith only [h]

/-- A symmetry acts on the vertices of all the solids in the same way. -/
theorem exists_index (π : Equiv.Perm (Fin 4)) :
    ∃ σ : Fin 8 → Fin 8, σ.Surjective ∧ ∀ a i, solid a (σ i) = (symm π).toEuclideanLin (solid a i) := by
  have h : ∀ i, ∃ j, ∀ a, solid a j = (symm π).toEuclideanLin (solid a i) := by
    intro i
    rcases cases8 i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨tip (π k), fun a => by rw [solid_tip, solid_tip, symm_corner]⟩
    · exact ⟨top (π k), fun a => by rw [solid_top, solid_top, map_smul, symm_corner]⟩
  have h' : ∀ j, ∃ i, (∀ a, solid a j = (symm π).toEuclideanLin (solid a i)) := by
    intro j
    rcases cases8 j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨tip (π.symm k), fun a => by rw [solid_tip, solid_tip, symm_corner, π.apply_symm_apply]⟩
    · exact ⟨top (π.symm k), fun a => by rw [solid_top, solid_top, map_smul, symm_corner, π.apply_symm_apply]⟩
  have inj : ∀ {i j : Fin 8}, solid (1 / 2) i = solid (1 / 2) j → i = j := by
    intro i j hij
    have h0 := congrArg (fun x : ℝ³ => x 0) hij
    have h1 := congrArg (fun x : ℝ³ => x 1) hij
    have h2 := congrArg (fun x : ℝ³ => x 2) hij
    revert h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp [solid] <;> norm_num
  choose σ hσ using h
  refine ⟨σ, fun j => ?_, fun a i => hσ i a⟩
  obtain ⟨i, hi⟩ := h' j
  exact ⟨i, inj ((hσ i _).trans (hi _).symm)⟩

/-- Every orthogonal map that permutes the vertices of one of the solids permutes the vertices of all of them. -/
theorem Sym.all {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {G : M₃} (h : Sym a G) :
    ∃ σ : Fin 8 → Fin 8, σ.Surjective ∧ ∀ b i, solid b (σ i) = G.toEuclideanLin (solid b i) := by
  obtain ⟨g1, σ, -, hσ⟩ := h
  have g1' : Gᵀ * G = 1 := mul_eq_one_comm.mp g1
  have hin : ∀ x y : ℝ³, ⟪G.toEuclideanLin x, G.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← inner_transpose, ← MinimalityExtra.tel_mul, g1']; simp
  have n : ∀ k, ⟪corner k, corner k⟫ = 3 := fun k => by rw [inner3]; fin_cases k <;> simp [corner, cornerZ] <;> norm_num
  have key : ∀ k, ∃ l, G.toEuclideanLin (corner k) = corner l := by
    intro k
    have h2 := hσ (tip k)
    rw [solid_tip] at h2
    rcases cases8 (σ (tip k)) with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨l, by rw [← h2, hl, solid_tip]⟩
    · have h3 := hin (corner k) (corner k)
      rw [← h2, hl, solid_top, inner_smul_left, inner_smul_right, n, n] at h3
      simp at h3
      nlinarith only [h0, h1, h3]
  choose f hf using key
  have hinj : Function.Injective f := by
    intro i j hij
    have h2 : ⟪corner i, corner j⟫ = 3 := by rw [← hin, hf, hf, hij, n]
    rw [inner3] at h2
    revert h2
    fin_cases i <;> fin_cases j <;> simp [corner, cornerZ] <;> norm_num
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  obtain ⟨σ', s1, s2⟩ := exists_index π
  refine ⟨σ', s1, fun b i => ?_⟩
  rw [s2]
  rcases cases8 i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [solid_tip, symm_corner, hf]; rfl
  · rw [solid_top, map_smul, map_smul, symm_corner, hf]; rfl

/-! ### No passages in the limit -/

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

theorem tendsto_solid {α : ℕ → ℝ} {a : ℝ} (h : Tendsto α atTop (𝓝 a)) (i : Fin 8) : Tendsto (fun k => solid (α k) i) atTop (𝓝 (solid a i)) := by
  rcases cases8 i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [solid_tip]; exact tendsto_const_nhds
  · simp only [solid_top]; exact h.neg.smul_const _

theorem tendsto_turned {α : ℕ → ℝ} {a : ℝ} (h : Tendsto α atTop (𝓝 a)) (i : Fin 8) :
    Tendsto (fun k => turned (α k) i) atTop (𝓝 (turned a i)) := by
  simp only [turned_eq]
  exact ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (tendsto_solid h i)

/-- Passages of the solids `solid (α k)`, `α k → a`, do not tend to a pose of `solid a` with equal rotations, if its view is rigid or the normal of a
mirror and the condition `RigidAlong` holds at the normal. -/
theorem no_limit_of_good {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (hal : MirrorView.RigidAlong (turned a)) {R : M₃} (hR : R ∈ SO3) (hgood : Good a {normal} (view R))
    {α : ℕ → ℝ} (lα : Tendsto α atTop (𝓝 a)) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (lR : Tendsto Ro atTop (𝓝 R)) (ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0)) (hp : ∀ k, Pass (solid (α k)) (Ri k) (o k) (Ro k)) : False := by
  have hv : ∀ i, view R i = R 2 i := fun i => by rw [view, tel_apply]; simp
  have hRR := mul_transpose_self_of_mem hR
  have n22 : R 2 0 * R 2 0 + R 2 1 * R 2 1 + R 2 2 * R 2 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 2) 2
  have n02 : R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 0) 2
  have n12 : R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 1) 2
  have hv0 : view R ≠ 0 := by
    intro h
    rw [← hv, ← hv, ← hv, h] at n22
    simp at n22
  rcases hgood with h | ⟨G, hG, _, rfl, c, hc⟩
  · exact h.no_limit hR lR (tendsto_solid lα) hRi hRo ld hp
  -- the view is the normal of a mirror
  obtain ⟨σ, hσ, g2⟩ := hG.all h0 h1
  have g1 := hG.1
  let N : M₃ := G * turnᵀ
  have hN : N * Nᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ turn, turn_transpose_mul, Matrix.one_mul, g1]
  have orth : ∀ {M : M₃}, M ∈ SO3 → (M * N) * (M * N)ᵀ = 1 := by
    intro M hM
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul, mul_transpose_self_of_mem hM]
  have shN : ∀ (M : M₃) b i, sh (M * N) (turned b i) = sh M (solid b (σ i)) := by
    intro M b i
    have : (M * N).toEuclideanLin (turned b i) = M.toEuclideanLin (solid b (σ i)) := by
      rw [turned_eq, MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← MinimalityExtra.tel_mul turnᵀ, turn_transpose_mul, g2]
      simp
    rw [sh, sh, this]
  have hc' : ∀ i, R 2 i = c * (G i 0 + G i 1) := fun i => by
    rw [← hv, hc]; simp only [PiLp.smul_apply, tel_apply]; simp [normal]
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hv0 (by rw [hc, zero_smul])
  have col : ∀ i, R i 0 * R 2 0 + R i 1 * R 2 1 + R i 2 * R 2 2 = 0 → (R * N) i 2 = 0 := by
    intro i h
    rw [hc', hc', hc'] at h
    have : c * (R * N) i 2 = √2 / 2 * (R i 0 * (c * (G 0 0 + G 0 1)) + R i 1 * (c * (G 1 0 + G 1 1)) + R i 2 * (c * (G 2 0 + G 2 1))) := by
      simp [N, turn, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [h, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  have lmul : ∀ {A : ℕ → M₃} {L : M₃}, Tendsto A atTop (𝓝 L) → Tendsto (fun k => A k * N) atTop (𝓝 (L * N)) := fun h => h.mul tendsto_const_nhds
  let ρ : Fin 8 → Fin 8 := ![3, 1, 2, 0, 7, 5, 6, 4]
  refine MirrorView.no_limit (v := turned a) (σ := ρ) ?_ hal (w := fun k => turned (α k)) (tendsto_turned lα) (fun k i => ?_)
    (M := fun k => Ro k * N) (M' := fun k => Ri k * N) (L := R * N) (o := o) (fun k => orth (hRo _)) (fun k => orth (hRi _))
    (lmul lR) (col 0 n02) (col 1 n12) ?_ (fun k m0 m1 i => ?_) (fun k h0 => ?_)
  · intro i hi
    have w0 : √2 ≠ 0 := by positivity
    fin_cases i <;> simp [turned, w0, h0.ne', ρ] at hi ⊢
  · fin_cases i <;> simp [turned, ρ]
  · have := lmul ld
    simpa [Matrix.sub_mul] using this
  · by_cases hm : (!₂[m0, m1] : ℝ²) = 0
    · have e0 : m0 = 0 := by simpa using congrArg (fun x : ℝ² => x 0) hm
      have e1 : m1 = 0 := by simpa using congrArg (fun x : ℝ² => x 1) hm
      exact ⟨i, by simp [e0, e1]⟩
    · obtain ⟨j, hj⟩ := hp k _ hm (σ i)
      obtain ⟨j, rfl⟩ := hσ j
      refine ⟨j, ?_⟩
      rw [shN, shN]
      simp [PiLp.inner_apply, Fin.sum_univ_two] at hj
      linarith
  · -- a passage is not the trivial fit or its mirror image
    have e1 : o k = 0 := congrArg Prod.snd h0
    have e2 := MirrorView.eq_or_neg (orth (hRo k)) (orth (hRi k)) (congrArg Prod.fst h0)
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪(!₂[1, 0] : ℝ²), sh (Ro k) (solid (α k) j)⟫
    obtain ⟨i, rfl⟩ := hσ i
    have m0 : (!₂[1, 0] : ℝ²) ≠ 0 := fun h => by simpa using congrArg (fun x : ℝ² => x 0) h
    rcases e2 with e2 | e2
    · obtain ⟨j, hj⟩ := hp k _ m0 (σ i)
      rw [e1, zero_add, ← shN, e2, shN] at hj
      exact absurd (hi j) (not_le.2 hj)
    · obtain ⟨j, hj⟩ := hp k _ m0 (σ (ρ i))
      rw [e1, zero_add, ← shN, e2 _ (turned (α k) i) (by fin_cases i <;> simp [turned, ρ]) (by fin_cases i <;> simp [turned, ρ])
        (by fin_cases i <;> simp [turned, ρ]), shN] at hj
      exact absurd (hi j) (not_le.2 hj)

/-! ### The solids near a given one -/

/-- Each fit of `solid a` into itself, contact allowed, is one of the 24 symmetries of the tetrahedron. -/
def FitsOnlyTrivially (a : ℝ) : Prop :=
  ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (solid a i) ∈ convexHull ℝ (Set.range fun j => sh Ro (solid a j))) →
    ∃ π : Equiv.Perm (Fin 4), ∀ i, sh Ri (corner i) = sh Ro (corner (π i))

/-- A rotation is known from the shadows of the corners. -/
theorem eq_of_sh_corner {R R' : M₃} (hR : R ∈ SO3) (hR' : R' ∈ SO3) (h : ∀ i, sh R (corner i) = sh R' (corner i)) : R = R' := by
  have row : ∀ j, R 0 j = R' 0 j ∧ R 1 j = R' 1 j := by
    have h0 := fun i => congrArg (fun x : ℝ² => x 0) (h i)
    have h1 := fun i => congrArg (fun x : ℝ² => x 1) (h i)
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have b0 := h1 0
    have b1 := h1 1
    have b2 := h1 2
    simp [sh_eq, corner, cornerZ] at a0 a1 a2 b0 b1 b2
    intro j
    fin_cases j <;> constructor <;> simp <;> linarith
  -- the third row is the cross product of the first two
  have third : ∀ {M : M₃}, M ∈ SO3 → M 2 0 = M 0 1 * M 1 2 - M 0 2 * M 1 1 ∧ M 2 1 = M 0 2 * M 1 0 - M 0 0 * M 1 2 ∧
      M 2 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    intro M hM
    have h1 : M.adjugate = Mᵀ := by
      have h2 : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, (Matrix.mem_specialOrthogonalGroup_iff.1 hM).2, one_smul]
      calc M.adjugate = (Mᵀ * M) * M.adjugate := by rw [transpose_mul_self_of_mem hM, Matrix.one_mul]
        _ = Mᵀ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [Matrix.adjugate_fin_three] at h1
    have c0 := congrFun (congrFun h1 0) 2
    have c1 := congrFun (congrFun h1 1) 2
    have c2 := congrFun (congrFun h1 2) 2
    simp at c0 c1 c2
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨p0, p1, p2⟩ := third hR
  obtain ⟨q0, q1, q2⟩ := third hR'
  simp only [(row 0).1, (row 0).2, (row 1).1, (row 1).2, (row 2).1, (row 2).2] at p0 p1 p2
  ext i j
  fin_cases i
  · exact (row j).1
  · exact (row j).2
  · fin_cases j
    exacts [p0.trans q0.symm, p1.trans q1.symm, p2.trans q2.symm]

theorem norm_solid_le {a : ℝ} (ha : |a| ≤ 1) (i : Fin 8) : ‖solid a i‖ ≤ 2 := by
  have n : ∀ k, ‖corner k‖ ≤ 2 := fun k => by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← real_inner_self_eq_norm_sq, inner3]
    fin_cases k <;> simp [corner, cornerZ] <;> norm_num
  rcases cases8 i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [solid_tip]; exact n k
  · rw [solid_top, norm_smul, norm_neg, Real.norm_eq_abs]
    nlinarith only [ha, n k, norm_nonneg (corner k)]

/-- **No passages of the solids near a given one**, if this one has only the trivial fits and its views are rigid, except the normals of the mirrors. -/
theorem no_pass_near {a₀ : ℝ} (h0 : 1 / 3 < a₀) (h1 : 3 * a₀ ^ 2 < 1) (hfit : FitsOnlyTrivially a₀) (hgood : ∀ u : ℝ³, u ≠ 0 → Good a₀ {normal} u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, |a - a₀| < ε → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (solid a) Ri o Ro := by
  have hlt : a₀ < 1 := by nlinarith only [h0, h1]
  by_contra hcon
  have key : ∀ k : ℕ, ∃ a, |a - a₀| < 1 / ((k : ℝ) + 1) ∧ ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass (solid a) Ri o Ro := by
    intro k
    by_contra hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun a ha Ri hRi Ro hRo o hp => hk ⟨a, ha, Ri, hRi, Ro, hRo, o, hp⟩⟩
  choose α eα Ri hRi Ro hRo o hp using key
  have lα : Tendsto α atTop (𝓝 a₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (eα k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  -- the solids are bounded, so the poses have a limit
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ k ≥ n₀, |α k| ≤ 1 := by
    have h2 := lα.abs.eventually (gt_mem_nhds (abs_lt.2 ⟨by linarith, hlt⟩ : |a₀| < 1))
    obtain ⟨n₀, h3⟩ := eventually_atTop.1 h2
    exact ⟨n₀, fun k hk => (h3 k hk).le⟩
  obtain ⟨⟨o₀, A, R⟩, ⟨-, hA, hR⟩, ψ, hψ, hlim⟩ :=
    ((isCompact_closedBall (0 : ℝ²) (2 * 2)).prod (isCompact_SO3.prod isCompact_SO3)).tendsto_subseq
      (x := fun k => (o (k + n₀), Ri (k + n₀), Ro (k + n₀)))
      (fun k => ⟨mem_closedBall_zero_iff.mpr ((hp _).norm_offset_le (hRi _) (hRo _) (norm_solid_le (hn₀ _ (by omega)))), hRi _, hRo _⟩)
  let φ : ℕ → ℕ := fun k => ψ k + n₀
  have hφ : Tendsto φ atTop atTop := (tendsto_add_atTop_nat n₀).comp hψ.tendsto_atTop
  have lo : Tendsto (fun k => o (φ k)) atTop (𝓝 o₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => (Ri (φ k), Ro (φ k))) atTop (𝓝 (A, R)) := (continuous_snd.tendsto _).comp hlim
  have lA : Tendsto (fun k => Ri (φ k)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp l2
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := (continuous_snd.tendsto _).comp l2
  have lw := tendsto_solid (lα.comp hφ)
  -- the limit is a fit
  have hfits : ∀ i, o₀ + sh A (solid a₀ i) ∈ convexHull ℝ (Set.range fun j => sh R (solid a₀ j)) := by
    intro i
    by_contra hi
    obtain ⟨m, hm⟩ := exists_separating hi
    have hm0 : m ≠ 0 := by
      rintro rfl
      simpa using hm 0
    have hev : ∀ᶠ k in atTop, ∀ j, ⟪m, sh (Ro (φ k)) (solid (α (φ k)) j)⟫ < ⟪m, o (φ k) + sh (Ri (φ k)) (solid (α (φ k)) i)⟫ := by
      rw [eventually_all]
      intro j
      exact (tendsto_const_nhds.inner (tendsto_sh lR (lw j))).eventually_lt (tendsto_const_nhds.inner (lo.add (tendsto_sh lA (lw i)))) (hm j)
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨j, hj⟩ := hp (φ k) m hm0 i
    exact lt_asymm hj (hk j)
  obtain ⟨π, hπ⟩ := hfit A hA R hR o₀ hfits
  -- correct the inner poses by the symmetry
  have hG : symm π ∈ Matrix.orthogonalGroup (Fin 3) ℝ := MinimalityExtra.orth_iff.2 (symm_orth π)
  let T : M₃ → M₃ := fun M => Matrix.diagonal ![1, 1, (symm π).det] * M * (symm π)ᵀ
  have hT : ∀ {M}, M ∈ SO3 → T M ∈ SO3 := fun hM => MinimalityExtra.new_rot hG hM
  have hTs : ∀ M y, sh (T M) ((symm π).toEuclideanLin y) = sh M y := by
    intro M y
    rw [← MirrorCap.sh_mul, Matrix.mul_assoc, MinimalityExtra.orth_iff' hG, Matrix.mul_one]
    exact MinimalityExtra.proj_diag _ _ _
  have hTA : T A = R := by
    refine eq_of_sh_corner (hT hA) hR fun i => ?_
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [← hπ, ← symm_corner, hTs]
  have lT : Tendsto (fun k => T (Ri (φ k))) atTop (𝓝 R) := by
    rw [← hTA]
    exact (tendsto_const_nhds.mul lA).mul tendsto_const_nhds
  obtain ⟨σ, hσ, hs⟩ := exists_index π
  refine no_limit_of_good (by linarith) hlt (rigidAlong h0 h1) hR (hgood _ (ThreefoldNear.view_ne hR)) (lα.comp hφ) (fun k => hT (hRi (φ k)))
    (fun k => hRo (φ k)) lR (by simpa using lT.sub lR) (o := fun k => o (φ k)) fun k m hm i => ?_
  obtain ⟨i, rfl⟩ := hσ i
  obtain ⟨j, hj⟩ := hp (φ k) m hm i
  refine ⟨j, ?_⟩
  rw [Function.comp, hs, hTs]
  exact hj

theorem not_coplanar {a : ℝ} : ¬ Coplanar ℝ ((univ.image (solid a) : Finset ℝ³) : Set ℝ³) := by
  have m : ∀ i, solid a i ∈ univ.image (solid a) := fun i => mem_image_of_mem _ (mem_univ i)
  refine Noperts.not_coplanar_of_det3_ne_zero (m 0) (m 1) (m 2) (m 3) ?_
  norm_num [solid, Noperts.det3, Matrix.det_fin_three]

/-- **The solids near a rigid one with only the trivial fits are Noperts.** -/
theorem isNopert_near {a₀ : ℝ} (h0 : 1 / 3 < a₀) (h1 : 3 * a₀ ^ 2 < 1) (hfit : FitsOnlyTrivially a₀) (hgood : ∀ u : ℝ³, u ≠ 0 → Good a₀ {normal} u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, |a - a₀| < ε → IsNopert (univ.image (solid a)) := by
  obtain ⟨ε, hε, H⟩ := no_pass_near h0 h1 hfit hgood
  refine ⟨ε, hε, fun a ha => ⟨not_coplanar, fun hR => ?_⟩⟩
  obtain ⟨Ri, hRi, Ro, hRo, o, hP⟩ := exists_pass_of_isRupert hR
  exact H a ha Ri hRi Ro hRo o hP

/-- For `1/2 ≤ a` the views that are not rigid for a simple reason are `(x, y, z)` with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z`. -/
theorem good_of_views {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1)
    (H : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → (1 - a) * (x - y) ≤ 2 * a * z → ¬ (x = y ∧ z = 0) → RigidAt (solid a) !₂[x, y, z])
    (u : ℝ³) (hu : u ≠ 0) : Good a {normal} u := by
  refine good_of_cone (fun x y z hz hy hx hx0 => ?_) hu
  rcases lt_or_ge (2 * a * z) ((1 - a) * (x - y)) with h2 | h2
  · exact Or.inl (rigidAt_axis h0 h1 hz hy h2)
  by_cases h3 : x = y ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := h3
    refine Or.inr ⟨1, ⟨by simp, id, Function.surjective_id, fun i => by simp⟩, _, rfl, x, ?_⟩
    ext k; fin_cases k <;> simp [normal]
  · exact Or.inl (H x y z hz hy hx hx0 h2 h3)

/-! ### No two of the solids are similar -/

theorem dist_sq (a : ℝ) (i j : Fin 8) : dist (solid a i) (solid a j) ^ 2 =
    (solid a i 0 - solid a j 0) ^ 2 + (solid a i 1 - solid a j 1) ^ 2 + (solid a i 2 - solid a j 2) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner3]
  simp only [PiLp.sub_apply]; ring

/-- The longest distance is `√8`. -/
theorem dist_sq_le {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 3 / 5) (i j : Fin 8) : dist (solid a i) (solid a j) ^ 2 ≤ 8 := by
  rw [dist_sq]
  fin_cases i <;> fin_cases j <;> simp [solid] <;> nlinarith

/-- The shortest distance is `√8 a`. -/
theorem le_dist_sq {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 3 / 5) {i j : Fin 8} (h : i ≠ j) : 8 * a ^ 2 ≤ dist (solid a i) (solid a j) ^ 2 := by
  rw [dist_sq]
  revert h
  fin_cases i <;> fin_cases j <;> simp [solid] <;> nlinarith

/-- **No two of the solids are similar**, whatever the order of the vertices. -/
theorem eq_of_similar {a b : ℝ} (a0 : 0 < a) (a1 : a ≤ 3 / 5) (b0 : 0 < b) (b1 : b ≤ 3 / 5) {σ : Equiv.Perm (Fin 8)}
    (h : solid a ∼ solid b ∘ σ) : a = b := by
  obtain ⟨r, -, hr⟩ := similar_iff_exists_dist_eq.1 h
  have hr' : ∀ i j, dist (solid a i) (solid a j) ^ 2 = (r : ℝ) ^ 2 * dist (solid b (σ i)) (solid b (σ j)) ^ 2 := fun i j => by
    rw [hr, mul_pow]; rfl
  have long : ∀ c, dist (solid c 0) (solid c 1) ^ 2 = 8 := fun c => by rw [dist_sq]; simp [solid]; norm_num
  have short : ∀ c, dist (solid c 4) (solid c 5) ^ 2 = 8 * c ^ 2 := fun c => by rw [dist_sq]; simp [solid]; ring
  have r2 := sq_nonneg (r : ℝ)
  have e1 := hr' 0 1
  have e2 := hr' (σ.symm 0) (σ.symm 1)
  have e3 := hr' 4 5
  have e4 := hr' (σ.symm 4) (σ.symm 5)
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at e2 e4
  rw [long] at e1 e2
  rw [short] at e3 e4
  have d1 := dist_sq_le b0 b1 (σ 0) (σ 1)
  have d2 := dist_sq_le a0 a1 (σ.symm 0) (σ.symm 1)
  have d3 := le_dist_sq b0 b1 (i := σ 4) (j := σ 5) (fun h => absurd (σ.injective h) (by decide))
  have d4 := le_dist_sq a0 a1 (i := σ.symm 4) (j := σ.symm 5) (fun h => absurd (σ.symm.injective h) (by decide))
  have r1 : (r : ℝ) ^ 2 = 1 := by nlinarith only [e1, e2, d1, d2]
  rw [r1] at e3 e4
  have : a ^ 2 = b ^ 2 := by linarith only [e3, e4, d3, d4]
  nlinarith only [a0, b0, e3, e4, d3, d4]

/-- **The triakis tetrahedra with `a` close to `11/20` are Noperts, and no two of them are similar**, if the one with `a = 11/20` has only the trivial fits, and if its views
`(x, y, z)` with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z` are rigid to first order, except the normal `(1, 1, 0)`. -/
theorem family_of_fits (hfit : FitsOnlyTrivially (11 / 20))
    (hrig : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → (1 - 11 / 20) * (x - y) ≤ 2 * (11 / 20) * z → ¬ (x = y ∧ z = 0) → RigidAt (solid (11 / 20)) !₂[x, y, z]) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a - 11 / 20| < ε → IsNopert (Finset.univ.image (solid a))) ∧
      ∀ a b, |a - 11 / 20| < ε → |b - 11 / 20| < ε → (∃ σ : Equiv.Perm (Fin 8), Similar (solid a) (solid b ∘ σ)) → a = b := by
  obtain ⟨ε, hε, H⟩ := isNopert_near (a₀ := 11 / 20) (by norm_num) (by norm_num) hfit (good_of_views (by norm_num) (by norm_num) hrig)
  refine ⟨min ε (1 / 20), lt_min hε (by norm_num), fun a ha => H a (ha.trans_le (min_le_left _ _)), fun a b ha hb ⟨σ, h⟩ => ?_⟩
  have a1 := abs_lt.1 (ha.trans_le (min_le_right _ _))
  have b1 := abs_lt.1 (hb.trans_le (min_le_right _ _))
  exact eq_of_similar (by linarith only [a1]) (by linarith) (by linarith only [b1]) (by linarith only [b1]) h

end TriakisTetrahedron
