module

public import MinimalityExtra.ChippedRupert
public import MinimalityExtra.ApexEdgeView
public import MinimalityExtra.MirrorView

/-!
# The solids near the Chipped M18

`chippedFamily g x z τ ν N` is the family of `ChippedFamily.lean`, and `chipped0` is its member that is the Chipped M18, up to scale and position.
Three facts about this one solid are hypotheses here:

* `FitsOnlyTrivially`: each shadow of the solid that lies in another one, contact allowed, is the same shadow, up to a symmetry of the solid;
* `RigidOffSpecialViews`: the solid is rigid to first order at all views, except along the three edges at the apex and along the normals of the mirrors;
* `RigidAtMirror`: the condition of `MirrorView.lean` at the normal of a mirror.

`no_pass_near`: then the members with `g ≤ 0` close to the Chipped M18 have no passage. The proof takes a limit of passages. The limit is a fit of the
Chipped M18, so it is a symmetry. The symmetries of the members are the same six maps, so after a correction of the inner poses both poses have the
same limit. Then `RigidAt.no_limit`, `MirrorView.no_limit` and `ApexEdgeView.no_limit` exclude the three kinds of views.

`not_isRupert_iff`: the members close to the Chipped M18 are Rupert exactly if `g > 0`.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace MinimalityExtra.ChippedNear

open Robust ThreefoldNear

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-! ### The coordinates -/

/-- The nine values of the coordinates of the vertices. -/
noncomputable def val (x z τ ν N : ℝ) : Fin 9 → ℝ :=
  ![0, N, 1 - chipY ν N, chipY ν N, N - ν * chipS x z τ ν N, chipS x z τ ν N - chipH x z τ ν N, chipH x z τ ν N, x, z]

/-- The coordinates of the vertices, as places in the list `val`. -/
def lab : Fin 19 → Fin 3 → Fin 9 :=
  ![![1, 0, 0], ![2, 3, 0], ![2, 0, 3], ![4, 5, 6], ![4, 6, 5], ![0, 0, 0], ![7, 7, 8], ![7, 8, 7], ![5, 4, 6], ![5, 6, 4],
    ![3, 2, 0], ![3, 0, 2], ![0, 1, 0], ![0, 0, 1], ![0, 2, 3], ![0, 3, 2], ![6, 4, 5], ![6, 5, 4], ![8, 7, 7]]

theorem family_eq (g x z τ ν N : ℝ) (i : Fin 19) :
    chippedFamily g x z τ ν N i = ∑ j, val x z τ ν N (lab i j) • chippedEdge g j := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> rfl

/-- A permutation of the edges permutes the vertices. -/
theorem lab_perm : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 19), ∃ i', ∀ j, lab i' (π j) = lab i j := by decide +kernel

/-- Up to a permutation of the edges there are five kinds of vertices. -/
theorem lab_kind : ∀ (i : Fin 19) (j : Fin 3), ∃ i' j', (i' = 0 ∨ i' = 1 ∨ i' = 3 ∨ i' = 5 ∨ i' = 6) ∧ lab i j = lab i' j' ∧
    ((lab i (j + 1) = lab i' (j' + 1) ∧ lab i (j + 2) = lab i' (j' + 2)) ∨ (lab i (j + 1) = lab i' (j' + 2) ∧ lab i (j + 2) = lab i' (j' + 1))) := by
  decide +kernel

/-- The parameters are close to those of the Chipped M18. -/
structure Close (δ x z τ ν N : ℝ) : Prop where
  x : |x - 64 / 81| < δ
  z : |z - 22 / 81| < δ
  τ : |τ| < δ
  ν : |ν - 1 / 7| < δ
  N : |N - 53 / 54| < δ

variable {x z τ ν N : ℝ}

theorem val_nonneg (h : Close (1 / 10000) x z τ ν N) (l : Fin 9) : 0 ≤ val x z τ ν N l := by
  obtain ⟨-, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ChippedRupert.chip_bounds h.x h.z h.τ h.ν h.N
  have h1 := abs_lt.1 h.x
  have h2 := abs_lt.1 h.z
  have h5 := abs_lt.1 h.N
  fin_cases l <;> simp [val] <;> linarith

/-- The three chips. -/
theorem chip (h : Close (1 / 10000) x z τ ν N) (i : Fin 19) (j : Fin 3) :
    val x z τ ν N (lab i j) + ν * (val x z τ ν N (lab i (j + 1)) + val x z τ ν N (lab i (j + 2))) ≤ N := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ChippedRupert.chip_bounds h.x h.z h.τ h.ν h.N
  have h1 := abs_lt.1 h.x
  have h2 := abs_lt.1 h.z
  have h4 := abs_lt.1 h.ν
  have h5 := abs_lt.1 h.N
  have n := val_nonneg h
  -- the coarse bound, for all rows that are not equalities
  have coarse : ∀ {a b c : ℝ}, 0 ≤ b → 0 ≤ c → a + 3 / 20 * (b + c) ≤ N → a + ν * (b + c) ≤ N := fun hb hc h => by
    linarith only [h, mul_nonneg (by linarith only [b7, b8, h4] : 0 ≤ 3 / 20 - ν) (add_nonneg hb hc)]
  obtain ⟨i', j', hi, e0, e⟩ := lab_kind i j
  have key : val x z τ ν N (lab i' j') + ν * (val x z τ ν N (lab i' (j' + 1)) + val x z τ ν N (lab i' (j' + 2))) ≤ N := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> fin_cases j' <;>
      first
        | (refine coarse (n _) (n _) ?_; simp [val, lab]; linarith)
        | (simp [val, lab]; done)
        | (simp [val, lab]; linarith only [b0])
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e0, e1, e2]
  · exact key
  · rw [add_comm (val x z τ ν N (lab i' (j' + 2)))]; exact key

theorem third : ∀ (ρ : Equiv.Perm (Fin 3)) (j : Fin 3), (ρ (j + 1) = ρ j + 1 ∧ ρ (j + 2) = ρ j + 2) ∨ (ρ (j + 1) = ρ j + 2 ∧ ρ (j + 2) = ρ j + 1) := by
  decide

theorem chip_perm (h : Close (1 / 10000) x z τ ν N) (ρ : Equiv.Perm (Fin 3)) (i : Fin 19) (j : Fin 3) :
    val x z τ ν N (lab i (ρ j)) + ν * (val x z τ ν N (lab i (ρ (j + 1))) + val x z τ ν N (lab i (ρ (j + 2)))) ≤ N := by
  have := chip h i (ρ j)
  rcases third ρ j with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact this
  · rw [add_comm (val x z τ ν N (lab i (ρ j + 2)))]; exact this

theorem lab_end : ∀ (j : Fin 3), ∃ i, lab i j = 1 ∧ ∀ k, k ≠ j → lab i k = 0 := by decide +kernel

/-! ### The Chipped M18 -/

/-- The member of the family that is the Chipped M18, up to scale and position. -/
noncomputable def chipped0 : Fin 19 → ℝ³ := chippedFamily 0 (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54)

/-- The values `val` for the Chipped M18. -/
def valQ : Fin 9 → ℚ := ![0, 53 / 54, 317 / 324, 7 / 324, 53 / 54 - 43 / 891, 301 / 891 - 7 / 81, 7 / 81, 64 / 81, 22 / 81]

theorem val_published (l : Fin 9) : val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) l = valQ l := by
  simp only [val, chipY_published, chipS_published, chipH_published]
  fin_cases l <;> simp [valQ] <;> norm_num

/-- The points farthest in the direction of two edges are off the face of these edges. -/
theorem far_pos_Q : ∀ (ρ : Equiv.Perm (Fin 3)) (i : Fin 19), (∀ j, valQ (lab j (ρ 0)) + valQ (lab j (ρ 1)) ≤ valQ (lab i (ρ 0)) + valQ (lab i (ρ 1))) →
    0 < valQ (lab i (ρ 2)) := by decide +kernel

theorem fixed_Q : ∀ i, valQ (lab i 0) = valQ (lab i 2) → lab i 0 = lab i 2 := by decide +kernel

/-! ### The symmetries -/

/-- The matrix that permutes the coordinates by `π`. -/
def permM (π : Equiv.Perm (Fin 3)) : M₃ := Matrix.of fun r c => if π c = r then 1 else 0

theorem permM_orth (π : Equiv.Perm (Fin 3)) : permM π * (permM π)ᵀ = 1 := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [permM, Matrix.transpose_apply, Matrix.of_apply]
  rw [Equiv.sum_comp π fun c => (if c = r then (1 : ℝ) else 0) * if c = s then 1 else 0]
  simp [Matrix.one_apply, eq_comm]

theorem permM_edge (π : Equiv.Perm (Fin 3)) (g : ℝ) (j : Fin 3) : (permM π).toEuclideanLin (chippedEdge g j) = chippedEdge g (π j) := by
  ext r
  obtain ⟨r, rfl⟩ := π.surjective r
  have e : ∀ (M : M₃) (y : ℝ³) r, (M.toEuclideanLin y) r = ∑ c, M r c * y c := fun M y r => by rw [tel_apply, Fin.sum_univ_three]
  rw [e]
  simp only [permM, Matrix.of_apply, π.injective.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [chippedEdge, π.injective.eq_iff]
  fin_cases r <;> generalize π _ = s <;> fin_cases s <;> simp

/-- The six symmetries map each member of the family to itself, with the same permutation of the vertices for all members. -/
theorem permM_family (π : Equiv.Perm (Fin 3)) : ∃ σ : Fin 19 → Fin 19, Function.Surjective σ ∧ (∀ i j, lab (σ i) (π j) = lab i j) ∧
    ∀ g x z τ ν N i, (permM π).toEuclideanLin (chippedFamily g x z τ ν N i) = chippedFamily g x z τ ν N (σ i) := by
  choose σ hσ using lab_perm π
  have inj : ∀ i i' : Fin 19, (∀ j, lab i j = lab i' j) → i = i' := by decide +kernel
  refine ⟨σ, Finite.surjective_of_injective fun i i' h => inj i i' fun j => by rw [← hσ i, ← hσ i', h], hσ, fun g x z τ ν N i => ?_⟩
  rw [family_eq, family_eq, map_sum, ← Equiv.sum_comp π fun j => val x z τ ν N (lab (σ i) j) • chippedEdge g j]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, permM_edge, hσ]

/-! ### The three facts about the Chipped M18 -/

/-- **Each fit of the Chipped M18 into itself, contact allowed, is one of its six symmetries**: if one of its shadows lies in another one, then the
shadows of the three edges at the apex are the same, up to a permutation. -/
def FitsOnlyTrivially : Prop :=
  ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², FitsItself (convexHull ℝ (Set.range chipped0)) Ri o Ro →
    ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (chippedEdge 0 i) = sh Ro (chippedEdge 0 (π i))

/-- **The Chipped M18 is rigid to first order** at all views that are neither along an edge at the apex nor along the normal of a mirror. -/
def RigidOffSpecialViews : Prop :=
  ∀ u : ℝ³, u ≠ 0 → (¬ ∃ (i : Fin 3) (c : ℝ), u = c • chippedEdge 0 i) → ¬ MirrorNormal (chippedEdge 0) u → RigidAt chipped0 u

/-- The Chipped M18 in a frame whose third axis is the normal of a mirror. The first two axes are the bisector of the edges `p₀`, `p₂`, and the edge
`p₁`. -/
noncomputable def mirrored0 (i : Fin 19) : ℝ³ :=
  let c := chippedCoord (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) i
  !₂[√2 / 2 * (c.1 + c.2.2), c.2.1, √2 / 2 * (c.1 - c.2.2)]

/-- The condition of `MirrorView.lean` for the Chipped M18: no first-order motion within the mirror. -/
def RigidAtMirror : Prop := MirrorView.RigidAlong mirrored0

/-! ### Limits -/

/-- The values depend continuously on the parameters. -/
theorem tendsto_val {x z τ ν N : ℕ → ℝ} (lx : Tendsto x atTop (𝓝 (64 / 81))) (lz : Tendsto z atTop (𝓝 (22 / 81))) (lτ : Tendsto τ atTop (𝓝 0))
    (lν : Tendsto ν atTop (𝓝 (1 / 7))) (lN : Tendsto N atTop (𝓝 (53 / 54))) (l : Fin 9) :
    Tendsto (fun k => val (x k) (z k) (τ k) (ν k) (N k) l) atTop (𝓝 (val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) l)) := by
  have c1 : ∀ c : ℝ, Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := fun c => tendsto_const_nhds
  have ly : Tendsto (fun k => chipY (ν k) (N k)) atTop (𝓝 (chipY (1 / 7) (53 / 54))) :=
    ((c1 1).sub lN).div ((c1 1).sub lν) (by norm_num)
  have ls : Tendsto (fun k => chipS (x k) (z k) (τ k) (ν k) (N k)) atTop (𝓝 (chipS (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54))) :=
    ((lx.add lz).mul (((c1 1).add lτ).sub lN)).div ((((c1 1).add lτ).sub lx).sub ((lx.add lz).mul lν)) (by norm_num)
  have lh : Tendsto (fun k => chipH (x k) (z k) (τ k) (ν k) (N k)) atTop (𝓝 (chipH (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54))) :=
    (lz.mul (((lN.sub (lν.mul ls)).add ls).sub (c1 1))).div ((lz.sub (c1 1)).add ((c1 2).mul lx)) (by norm_num)
  fin_cases l
  exacts [c1 0, lN, (c1 1).sub ly, ly, lN.sub (lν.mul ls), ls.sub lh, lh, lx, lz]

theorem tendsto_edge {g : ℕ → ℝ} (lg : Tendsto g atTop (𝓝 0)) (j : Fin 3) : Tendsto (fun k => chippedEdge (g k) j) atTop (𝓝 (chippedEdge 0 j)) := by
  have : Continuous fun g : ℝ => chippedEdge g j := by unfold chippedEdge; fun_prop
  exact (this.tendsto 0).comp lg

theorem tendsto_family {g x z τ ν N : ℕ → ℝ} (lg : Tendsto g atTop (𝓝 0)) (lx : Tendsto x atTop (𝓝 (64 / 81))) (lz : Tendsto z atTop (𝓝 (22 / 81)))
    (lτ : Tendsto τ atTop (𝓝 0)) (lν : Tendsto ν atTop (𝓝 (1 / 7))) (lN : Tendsto N atTop (𝓝 (53 / 54))) (i : Fin 19) :
    Tendsto (fun k => chippedFamily (g k) (x k) (z k) (τ k) (ν k) (N k) i) atTop (𝓝 (chipped0 i)) := by
  rw [chipped0]
  simp only [family_eq]
  exact tendsto_finsetSum _ fun j _ => (tendsto_val lx lz lτ lν lN _).smul (tendsto_edge lg j)

/-! ### Views along an edge at the apex -/

/-- The members of the family satisfy the conditions of `ApexEdgeView.lean`, for each of the three edges. -/
theorem corner {g : ℝ} (hg : |g| < 1 / 10000) (h : Close (1 / 10000) x z τ ν N) (ρ : Equiv.Perm (Fin 3)) :
    ApexEdgeView.Corner g ν N (chippedEdge g ∘ ρ) (fun i => val x z τ ν N (lab i (ρ 0))) (fun i => val x z τ ν N (lab i (ρ 1)))
      (fun i => val x z τ ν N (lab i (ρ 2))) (chippedFamily g x z τ ν N) := by
  have hg := abs_lt.1 hg
  have hs := sym_chippedEdge (g := g) (by linarith) (by linarith)
  have n := val_nonneg h
  have v0 : val x z τ ν N 0 = 0 := rfl
  have v1 : val x z τ ν N 1 = N := rfl
  have hν := abs_lt.1 h.ν
  have zero : ∀ j, val x z τ ν N (lab 5 j) = 0 := fun j => by rw [show lab 5 j = 0 by revert j; decide, v0]
  have ends : ∀ j : Fin 3, ∃ i, val x z τ ν N (lab i (ρ j)) = N ∧ ∀ k, k ≠ j → val x z τ ν N (lab i (ρ k)) = 0 := fun j => by
    obtain ⟨i, h1, h2⟩ := lab_end (ρ j)
    exact ⟨i, by rw [h1, v1], fun k hk => by rw [h2 _ (ρ.injective.ne hk), v0]⟩
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i => ⟨n _, n _, n _⟩, fun i => chip_perm h ρ i 0, fun i => ?_, fun i => ?_,
    ⟨5, zero _, zero _, zero _⟩, ?_, ?_, ?_⟩
  · simpa using hs (ρ i) (ρ i)
  · simpa [ρ.injective.eq_iff, hij] using hs (ρ i) (ρ j)
  · rw [family_eq, ← Equiv.sum_comp ρ, Fin.sum_univ_three]; rfl
  · have := chip_perm h ρ i 1
    rw [add_comm (val x z τ ν N (lab i (ρ (1 + 1))))] at this
    exact this
  · have := chip_perm h ρ i 2
    have := mul_nonneg (by linarith : 0 ≤ ν) (add_nonneg (n (lab i (ρ (2 + 1)))) (n (lab i (ρ (2 + 2)))))
    linarith
  · obtain ⟨i, h1, h2⟩ := ends 0
    exact ⟨i, h1, h2 1 (by decide), h2 2 (by decide)⟩
  · obtain ⟨i, h1, h2⟩ := ends 1
    exact ⟨i, h2 0 (by decide), h1, h2 2 (by decide)⟩
  · obtain ⟨i, h1, h2⟩ := ends 2
    exact ⟨i, h2 0 (by decide), h2 1 (by decide), h1⟩

/-- A sequence of members of the family that tends to the Chipped M18. -/
structure Seq (g x z τ ν N : ℕ → ℝ) : Prop where
  close : ∀ k, Close (1 / 10000) (x k) (z k) (τ k) (ν k) (N k)
  small : ∀ k, |g k| < 1 / 10000
  g : Tendsto g atTop (𝓝 0)
  x : Tendsto x atTop (𝓝 (64 / 81))
  z : Tendsto z atTop (𝓝 (22 / 81))
  τ : Tendsto τ atTop (𝓝 0)
  ν : Tendsto ν atTop (𝓝 (1 / 7))
  N : Tendsto N atTop (𝓝 (53 / 54))

theorem Seq.comp {g x z τ ν N : ℕ → ℝ} (S : Seq g x z τ ν N) {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) :
    Seq (g ∘ φ) (x ∘ φ) (z ∘ φ) (τ ∘ φ) (ν ∘ φ) (N ∘ φ) :=
  ⟨fun _ => S.close _, fun _ => S.small _, S.g.comp h, S.x.comp h, S.z.comp h, S.τ.comp h, S.ν.comp h, S.N.comp h⟩

theorem edge_no_limit {g x z τ ν N : ℕ → ℝ} (S : Seq g x z τ ν N) (hg : ∀ k, g k ≤ 0) {R : M₃} (hR : R ∈ SO3) {i : Fin 3} {c : ℝ}
    (hc : view R = c • chippedEdge 0 i) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (lRo : Tendsto Ro atTop (𝓝 R)) (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0))
    (hp : ∀ k, Pass (chippedFamily (g k) (x k) (z k) (τ k) (ν k) (N k)) (Ri k) (o k) (Ro k)) : False := by
  obtain ⟨ρ, -, rfl⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ (ρ.symm 0) = 0 ∧ ρ 2 = i := ⟨Equiv.swap 2 i, by simp, by simp⟩
  have hs := sym_chippedEdge (g := 0) (by norm_num) (by norm_num)
  have h1 : ⟪view R, view R⟫ = 1 := by
    have := ApexEdgeView.inner_pose hR (view R) (view R)
    rw [sh_view hR] at this
    simp only [PiLp.zero_apply, mul_zero, zero_add] at this
    have h0 : ⟪view R, view R⟫ ≠ 0 := inner_self_ne_zero.2 (view_ne hR)
    exact mul_left_cancel₀ h0 (by rw [this, mul_one])
  have hc2 : c * c = 1 := by
    rw [hc, real_inner_smul_left, real_inner_smul_right, hs] at h1
    simpa using h1
  refine ApexEdgeView.no_limit (fun k => corner (S.small k) (S.close k) ρ) hg (by norm_num : (0 : ℝ) < 1 / 7) (by norm_num : (0 : ℝ) < 53 / 54) S.g S.ν S.N
    (q := chippedEdge 0 ∘ ρ) (fun j => tendsto_edge S.g (ρ j)) (fun i => tendsto_val S.x S.z S.τ S.ν S.N _) (fun i => tendsto_val S.x S.z S.τ S.ν S.N _)
    (fun i => tendsto_val S.x S.z S.τ S.ν S.N _) (fun i hi => ?_) (R := R) ?_ lRo hRi hRo hd hp
  · simp only [val_published] at hi ⊢
    exact_mod_cast far_pos_Q ρ i fun j => by exact_mod_cast hi j
  · rcases mul_self_eq_one_iff.1 hc2 with h | h
    · left; rw [hc, h, one_smul]; rfl
    · right; rw [hc, h, neg_one_smul]; rfl

/-! ### Views along the normal of a mirror -/

/-- The change to a frame whose third axis is the normal of the mirror that exchanges the edges `p₀` and `p₂`. -/
noncomputable def turn : M₃ := !![√2 / 6, 2 * √2 / 3, √2 / 6; 2 / 3, -1 / 3, 2 / 3; -(√2 / 2), 0, √2 / 2]

theorem two : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem turn_orth : turn * turnᵀ = 1 := by
  have := two
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

theorem turn_transpose_mul : turnᵀ * turn = 1 := mul_eq_one_comm.1 turn_orth

theorem turn_edge (j : Fin 3) : turn.toEuclideanLin (chippedEdge 0 j) = (![!₂[√2 / 2, 0, √2 / 2], !₂[0, 1, 0], !₂[√2 / 2, 0, -(√2 / 2)]] : Fin 3 → ℝ³) j := by
  ext r
  rw [tel_apply]
  fin_cases j <;> fin_cases r <;> simp [turn, chippedEdge] <;> ring

theorem mirrored0_eq (i : Fin 19) : mirrored0 i = turn.toEuclideanLin (chipped0 i) := by
  rw [mirrored0, chipped0, chippedFamily, atEdges]
  simp only [map_add, map_smul, turn_edge]
  ext r
  fin_cases r <;> simp <;> ring

/-- All members have the mirror in this frame. -/
theorem turn_mirror {y y' : ℝ³} (h : y' = (permM (Equiv.swap 0 2)).toEuclideanLin y) :
    (turn.toEuclideanLin y') 0 = (turn.toEuclideanLin y) 0 ∧ (turn.toEuclideanLin y') 1 = (turn.toEuclideanLin y) 1 ∧
      (turn.toEuclideanLin y') 2 = -(turn.toEuclideanLin y) 2 := by
  have e0 : y' 0 = y 2 := by rw [h, tel_apply]; simp [permM, Equiv.swap_apply_def]
  have e1 : y' 1 = y 1 := by rw [h, tel_apply]; simp [permM, Equiv.swap_apply_def]
  have e2 : y' 2 = y 0 := by rw [h, tel_apply]; simp [permM, Equiv.swap_apply_def]
  rw [tel_apply, tel_apply, tel_apply, tel_apply, tel_apply, tel_apply, e0, e1, e2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [turn] <;> ring

theorem mirror_no_limit (hal : RigidAtMirror) {g x z τ ν N : ℕ → ℝ} (S : Seq g x z τ ν N) {R : M₃} (hR : R ∈ SO3)
    (hm : MirrorNormal (chippedEdge 0) (view R)) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (lRo : Tendsto Ro atTop (𝓝 R)) (hRi : ∀ k, Ri k ∈ SO3)
    (hRo : ∀ k, Ro k ∈ SO3) (hd : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0))
    (hp : ∀ k, Pass (chippedFamily (g k) (x k) (z k) (τ k) (ν k) (N k)) (Ri k) (o k) (Ro k)) : False := by
  obtain ⟨i, j, hij, c, hc⟩ := hm
  obtain ⟨π, rfl, rfl⟩ := exists_perm i j hij
  obtain ⟨σ, hσ, -, hσw⟩ := permM_family π
  obtain ⟨s, hs, hsl, hsw⟩ := permM_family (Equiv.swap 0 2)
  let w : ℕ → Fin 19 → ℝ³ := fun k => chippedFamily (g k) (x k) (z k) (τ k) (ν k) (N k)
  let D : M₃ := permM π * turnᵀ
  have hD : D * Dᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ turn, turn_transpose_mul, Matrix.one_mul, permM_orth]
  have orth : ∀ {M : M₃}, M ∈ SO3 → (M * D) * (M * D)ᵀ = 1 := by
    intro M hM
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.one_mul, mul_transpose_self_of_mem hM]
  have back : ∀ y, turnᵀ.toEuclideanLin (turn.toEuclideanLin y) = y := fun y => by
    rw [← MinimalityExtra.tel_mul, turn_transpose_mul]; simp
  have shD : ∀ (M : M₃) k i, sh (M * D) (turn.toEuclideanLin (w k i)) = sh M (w k (σ i)) := by
    intro M k i
    rw [MirrorCap.sh_mul, MinimalityExtra.tel_mul, back, hσw]
  have lmul : ∀ {A : ℕ → M₃} {L : M₃}, Tendsto A atTop (𝓝 L) → Tendsto (fun k => A k * D) atTop (𝓝 (L * D)) := fun h => h.mul tendsto_const_nhds
  -- the third axis of the frame is along the view
  have hax : sh (R * D) (!₂[0, 0, 1] : ℝ³) = 0 := by
    have h1 : (!₂[0, 0, 1] : ℝ³) = (√2 / 2) • turn.toEuclideanLin (chippedEdge 0 0 - chippedEdge 0 2) := by
      have := two
      rw [map_sub, turn_edge, turn_edge]
      ext r; fin_cases r <;> simp
      linarith
    rw [h1, ArcCap.sh_smul_right, MirrorCap.sh_mul, MinimalityExtra.tel_mul, back, map_sub, permM_edge, permM_edge, sh_eq_zero_of_view hR hc, smul_zero]
  have col0 : (R * D) 0 2 = 0 := by
    have := congrArg (fun y : ℝ² => y 0) hax
    simpa [sh_eq] using this
  have col1 : (R * D) 1 2 = 0 := by
    have := congrArg (fun y : ℝ² => y 1) hax
    simpa [sh_eq] using this
  have hmir : ∀ k, MirrorView.Mirror s fun i => turn.toEuclideanLin (w k i) := fun k i => turn_mirror (hsw _ _ _ _ _ _ i).symm
  refine MirrorView.no_limit (v := mirrored0) (σ := s) (fun i hi => ?_) hal (w := fun k i => turn.toEuclideanLin (w k i)) (fun i => ?_) hmir
    (M := fun k => Ro k * D) (M' := fun k => Ri k * D) (L := R * D) (o := o) (fun k => orth (hRo _)) (fun k => orth (hRi _))
    (lmul lRo) col0 col1 ?_ (fun k m0 m1 i => ?_) (fun k h0 => ?_)
  · -- a vertex in the mirror is fixed
    have h1 : val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) (lab i 0) = val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) (lab i 2) := by
      have h2 : mirrored0 i 2 = √2 / 2 * (val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) (lab i 0) - val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) (lab i 2)) := by
        fin_cases i <;> rfl
      rw [h2] at hi
      exact sub_eq_zero.1 ((mul_eq_zero.1 hi).resolve_left (by positivity))
    rw [val_published, val_published] at h1
    have h2 := fixed_Q i (by exact_mod_cast h1)
    have inj : ∀ i i' : Fin 19, (∀ j, lab i j = lab i' j) → i = i' := by decide +kernel
    refine inj _ _ fun j => ?_
    have h3 := hsl i
    fin_cases j
    · exact (h3 2).trans h2.symm
    · exact h3 1
    · exact (h3 0).trans h2
  · rw [mirrored0_eq]
    exact ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (tendsto_family S.g S.x S.z S.τ S.ν S.N i)
  · have := lmul hd
    simpa [Matrix.sub_mul] using this
  · obtain ⟨j, hj⟩ := ApexEdgeView.fits_of_pass (hp k) m0 m1 (σ i)
    obtain ⟨j, rfl⟩ := hσ j
    exact ⟨j, by simp only [shD]; exact hj⟩
  · -- a passage is not the trivial fit or its mirror image
    have e1 : o k = 0 := congrArg Prod.snd h0
    have e2 := MirrorView.eq_or_neg (orth (hRo k)) (orth (hRi k)) (congrArg Prod.fst h0)
    have hP := hp k
    rw [e1] at hP
    refine Pass.false_of_eq hP fun j => ?_
    obtain ⟨j, rfl⟩ := hσ j
    rcases e2 with e2 | e2
    · exact ⟨σ j, by rw [← shD, ← shD, e2]⟩
    · refine ⟨σ (s j), ?_⟩
      obtain ⟨m0, m1, m2⟩ := hmir k j
      change sh (Ro k) (w k (σ j)) = sh (Ri k) (w k (σ (s j)))
      rw [← shD, ← shD]
      exact (e2 _ _ m0.symm m1.symm (by rw [m2, neg_neg])).symm

/-! ### The composition -/

/-- **The members with `g ≤ 0` close to the Chipped M18 have no passage.** -/
theorem no_pass_near (hfit : FitsOnlyTrivially) (hrig : RigidOffSpecialViews) (hal : RigidAtMirror) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g x z τ ν N : ℝ, |g| < ε → Close ε x z τ ν N → g ≤ 0 →
      ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (chippedFamily g x z τ ν N) Ri o Ro := by
  by_contra hcon
  have l0 : Tendsto (fun k : ℕ => 1 / 10000 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10000)
    rwa [mul_zero] at this
  have key : ∀ k : ℕ, ∃ g x z τ ν N : ℝ, |g| < 1 / 10000 * (1 / ((k : ℝ) + 1)) ∧ Close (1 / 10000 * (1 / ((k : ℝ) + 1))) x z τ ν N ∧ g ≤ 0 ∧
      ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass (chippedFamily g x z τ ν N) Ri o Ro := by
    intro k
    by_contra hk
    exact hcon ⟨1 / 10000 * (1 / ((k : ℝ) + 1)), by positivity, fun g x z τ ν N h1 h2 h3 Ri hRi Ro hRo o hp =>
      hk ⟨g, x, z, τ, ν, N, h1, h2, h3, Ri, hRi, Ro, hRo, o, hp⟩⟩
  choose g x z τ ν N eg ec hg Ri hRi Ro hRo o hp using key
  have le1 : ∀ k : ℕ, 1 / 10000 * (1 / ((k : ℝ) + 1)) ≤ 1 / 10000 := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have lim : ∀ {f : ℕ → ℝ} {a : ℝ}, (∀ k, |f k - a| < 1 / 10000 * (1 / ((k : ℝ) + 1))) → Tendsto f atTop (𝓝 a) := fun h =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (h k).le) l0)
  have S : Seq g x z τ ν N := by
    refine ⟨fun k => ?_, fun k => (eg k).trans_le (le1 k), lim fun k => ?_, lim fun k => (ec k).x, lim fun k => (ec k).z, lim fun k => ?_,
      lim fun k => (ec k).ν, lim fun k => (ec k).N⟩
    · have h := ec k
      exact ⟨h.x.trans_le (le1 k), h.z.trans_le (le1 k), h.τ.trans_le (le1 k), h.ν.trans_le (le1 k), h.N.trans_le (le1 k)⟩
    · rw [sub_zero]; exact eg k
    · rw [sub_zero]; exact (ec k).τ
  clear ec eg
  let w : ℕ → Fin 19 → ℝ³ := fun k => chippedFamily (g k) (x k) (z k) (τ k) (ν k) (N k)
  have lw : ∀ i, Tendsto (fun k => w k i) atTop (𝓝 (chipped0 i)) := tendsto_family S.g S.x S.z S.τ S.ν S.N
  -- the solids are bounded, so the poses have a limit
  obtain ⟨C, hC⟩ : ∃ C, ∀ k i, ‖w k i‖ ≤ C := by
    have h1 : ∀ i, ∃ C, ∀ k, ‖w k i‖ ≤ C := fun i => by
      obtain ⟨C, hC⟩ := (lw i).norm.bddAbove_range
      exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
    choose C hC using h1
    exact ⟨∑ i, |C i|, fun k i => (hC i k).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  obtain ⟨⟨o₀, A, R⟩, ⟨-, hA, hR⟩, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : ℝ²) (2 * C)).prod (isCompact_SO3.prod isCompact_SO3)).tendsto_subseq
      (x := fun k => (o k, Ri k, Ro k))
      (fun k => ⟨mem_closedBall_zero_iff.mpr ((hp k).norm_offset_le (hRi k) (hRo k) (hC k)), hRi k, hRo k⟩)
  have hφ' := hφ.tendsto_atTop
  have lo : Tendsto (fun k => o (φ k)) atTop (𝓝 o₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => (Ri (φ k), Ro (φ k))) atTop (𝓝 (A, R)) := (continuous_snd.tendsto _).comp hlim
  have lA : Tendsto (fun k => Ri (φ k)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp l2
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := (continuous_snd.tendsto _).comp l2
  -- the limit is a fit
  have hfits : ∀ i, o₀ + sh A (chipped0 i) ∈ convexHull ℝ (Set.range fun j => sh R (chipped0 j)) := by
    intro i
    by_contra hi
    obtain ⟨m, hm⟩ := exists_separating hi
    have hm0 : m ≠ 0 := by
      rintro rfl
      simpa using hm 0
    have hev : ∀ᶠ k in atTop, ∀ j, ⟪m, sh (Ro (φ k)) (w (φ k) j)⟫ < ⟪m, o (φ k) + sh (Ri (φ k)) (w (φ k) i)⟫ := by
      rw [eventually_all]
      intro j
      exact (tendsto_const_nhds.inner (tendsto_sh lR ((lw j).comp hφ'))).eventually_lt
        (tendsto_const_nhds.inner (lo.add (tendsto_sh lA ((lw i).comp hφ')))) (hm j)
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨j, hj⟩ := hp (φ k) m hm0 i
    exact lt_asymm hj (hk j)
  obtain ⟨π, hπ⟩ := hfit A hA R hR o₀ (fitsItself_hull_iff.2 hfits)
  -- correct the inner poses by the symmetry
  have hG : permM π ∈ Matrix.orthogonalGroup (Fin 3) ℝ := MinimalityExtra.orth_iff.2 (permM_orth π)
  let T : M₃ → M₃ := fun M => Matrix.diagonal ![1, 1, (permM π).det] * M * (permM π)ᵀ
  have hT : ∀ {M}, M ∈ SO3 → T M ∈ SO3 := fun hM => MinimalityExtra.new_rot hG hM
  have hTs : ∀ M y, sh (T M) ((permM π).toEuclideanLin y) = sh M y := by
    intro M y
    rw [← MirrorCap.sh_mul, Matrix.mul_assoc, MinimalityExtra.orth_iff' hG, Matrix.mul_one]
    exact MinimalityExtra.proj_diag _ _ _
  have hTA : T A = R := by
    have h1 : ∀ i, sh (T A) (chippedEdge 0 i) = sh R (chippedEdge 0 i) := fun i => by
      obtain ⟨j, rfl⟩ := π.surjective i
      rw [← hπ, ← permM_edge, hTs]
    obtain ⟨e0, e1, e2, e01, e02, e12⟩ := (sym_chippedEdge (g := 0) (by norm_num) (by norm_num)).edges
    exact ArcCap.eq_of_sh_eq (by norm_num) le_rfl e0 e1 e2 e01 e02 e12 (hT hA) hR (h1 0) (h1 1) (h1 2)
  have lT : Tendsto (fun k => T (Ri (φ k))) atTop (𝓝 R) := by
    rw [← hTA]
    exact (tendsto_const_nhds.mul lA).mul tendsto_const_nhds
  obtain ⟨σ, hσ, -, hs⟩ := permM_family π
  have hP : ∀ k, Pass (w (φ k)) (T (Ri (φ k))) (o (φ k)) (Ro (φ k)) := fun k m hm i => by
    obtain ⟨i, rfl⟩ := hσ i
    obtain ⟨j, hj⟩ := hp (φ k) m hm i
    refine ⟨j, ?_⟩
    rw [show w (φ k) (σ i) = _ from (hs _ _ _ _ _ _ i).symm, hTs]
    exact hj
  have ld : Tendsto (fun k => T (Ri (φ k)) - Ro (φ k)) atTop (𝓝 0) := by simpa using lT.sub lR
  by_cases h1 : ∃ (i : Fin 3) (c : ℝ), view R = c • chippedEdge 0 i
  · obtain ⟨i, c, hc⟩ := h1
    exact edge_no_limit (S.comp hφ') (fun k => hg _) hR hc lR (fun k => hT (hRi _)) (fun k => hRo _) ld hP
  by_cases h2 : MirrorNormal (chippedEdge 0) (view R)
  · exact mirror_no_limit hal (S.comp hφ') hR h2 lR (fun k => hT (hRi _)) (fun k => hRo _) ld hP
  · exact (hrig _ (view_ne hR) h1 h2).no_limit hR lR (fun i => (lw i).comp hφ') (fun k => hT (hRi _)) (fun k => hRo _) ld hP

/-- **The solids of the family close to the Chipped M18 are Rupert exactly if `g > 0`**, that is, if the angles at the apex are acute. -/
theorem not_isRupert_iff (hfit : FitsOnlyTrivially) (hrig : RigidOffSpecialViews) (hal : RigidAtMirror) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10000 ∧ ∀ g x z τ ν N : ℝ, |g| < ε → |x - 64 / 81| < ε → |z - 22 / 81| < ε → |τ| < ε → |ν - 1 / 7| < ε → |N - 53 / 54| < ε →
      (¬ IsRupert (Finset.univ.image (chippedFamily g x z τ ν N)) ↔ g ≤ 0) := by
  obtain ⟨ε, hε, H⟩ := no_pass_near hfit hrig hal
  have m1 := min_le_left ε (1 / 10000)
  have m2 := min_le_right ε (1 / 10000)
  refine ⟨min ε (1 / 10000), lt_min hε (by norm_num), m2, fun g x z τ ν N hg hx hz hτ hν hN => ⟨fun h => ?_, fun h hR => ?_⟩⟩
  · by_contra h0
    have := (abs_lt.1 (hg.trans_le m2)).2
    exact h (ChippedRupert.isRupert_chippedFamily (not_le.1 h0) (by linarith) (hx.trans_le m2) (hz.trans_le m2) (hτ.trans_le m2) (hν.trans_le m2)
      (hN.trans_le m2))
  · obtain ⟨Ri, hRi, Ro, hRo, o, hP⟩ := exists_pass_of_isRupert hR
    exact H g x z τ ν N (hg.trans_le m1) ⟨hx.trans_le m1, hz.trans_le m1, hτ.trans_le m1, hν.trans_le m1, hN.trans_le m1⟩ h Ri hRi Ro hRo o hP

end MinimalityExtra.ChippedNear
